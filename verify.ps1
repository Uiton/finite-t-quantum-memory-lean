#requires -Version 7.0
[CmdletBinding()]
param([switch]$FetchCache, [switch]$CheckFilesOnly)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$utf8 = [System.Text.UTF8Encoding]::new($false)
$previousThreads = $env:LEAN_NUM_THREADS
$previousHook = $env:MATHLIB_NO_CACHE_ON_UPDATE
$encoding = [Console]::OutputEncoding
$root = $PSScriptRoot

function Invoke-LakeChecked([string[]]$Arguments) {
    & lake @Arguments
    if ($LASTEXITCODE -ne 0) { throw "lake $($Arguments -join ' ') failed with exit code $LASTEXITCODE" }
}

function Test-ReleaseBytes {
    $files = @(Get-ChildItem -LiteralPath 'MemoryProofs' -File -Recurse -Filter '*.lean')
    $files += @(Get-Item -Force -LiteralPath 'MemoryProofs.lean','AxiomAudit.lean','lakefile.toml','lake-manifest.json','lean-toolchain','verify.ps1','README.md','PROOF_GUIDE.md','.gitattributes','.gitignore')
    if ($files.Count -ne $expected.source_digests.Count) { throw 'File inventory differs from verification.json' }
    foreach ($file in $files) {
        $key = [IO.Path]::GetRelativePath($root, $file.FullName).Replace('\','/')
        $hash = (Get-FileHash -LiteralPath $file.FullName -Algorithm SHA512).Hash.ToLowerInvariant()
        if ($expected.source_digests[$key] -cne $hash) { throw "SHA-512 mismatch for $key. Check Git line endings." }
    }
}
Push-Location -LiteralPath $root
try {
    if ($CheckFilesOnly -and $FetchCache) { throw 'Use one verification mode at a time.' }
    [Console]::OutputEncoding = $utf8
    $expected = Get-Content -LiteralPath 'verification.json' -Raw -Encoding utf8 | ConvertFrom-Json -AsHashtable
    Test-ReleaseBytes
    $modules = @(Get-ChildItem -LiteralPath 'MemoryProofs' -Filter '*.lean' -File -Recurse)
    $leanFiles = $modules + @(Get-Item -LiteralPath 'MemoryProofs.lean','AxiomAudit.lean')
    $forbidden = '\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|opaque|unsafe)\b'
    $hits = @(Select-String -LiteralPath $leanFiles.FullName -Pattern $forbidden -CaseSensitive)
    if ($hits.Count) { throw ("Unexpected declaration or placeholder " + ($hits -join ' ')) }
    if ($modules.Count -ne $expected.proof_modules) { throw 'Module count mismatch' }
    Write-Host "Checked $($expected.source_digests.Count) SHA-512 digests and scanned $($leanFiles.Count) Lean files."
    if ($CheckFilesOnly) { Write-Host 'Files only. No Lean build or audit was run.'; return }

    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    if (-not $env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '4' }
    [void][IO.Directory]::CreateDirectory((Join-Path $root '.local'))
    $version = (Invoke-LakeChecked @('env','lean','--version')) | Select-Object -Last 1
    Write-Host $version
    if ($version -notmatch 'version 4\.19\.0\b' -or $version -notmatch '6caaee842e94') { throw 'Use the Lean release in lean-toolchain.' }
    $lock = Get-Content -LiteralPath 'lake-manifest.json' -Raw -Encoding utf8 | ConvertFrom-Json
    if ($lock.packages.Count -ne $expected.git_dependencies.Count) { throw 'Dependency inventory differs' }
    foreach ($pkg in $lock.packages) {
        $dir = Join-Path $root ".lake/packages/$($pkg.name)"
        $rev = & git -C $dir rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $rev -cne $pkg.rev -or $rev -cne $expected.git_dependencies[$pkg.name]) { throw "Wrong revision for $($pkg.name)" }
        & git -C $dir diff --quiet HEAD --
        if ($LASTEXITCODE -ne 0) { throw "Modified dependency $($pkg.name)" }
    }
    Write-Host "Checked $($lock.packages.Count) pinned Git dependencies."
    if ($FetchCache) {
        $wanted = @(Select-String -LiteralPath $modules.FullName -Pattern '^import (Mathlib(?:\.[A-Za-z0-9_.]+)*)$' |
            ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
        if (-not $wanted.Count) { throw 'No Mathlib imports found' }
        Invoke-LakeChecked (@('exe','cache','get') + $wanted) | Out-Host
    }
    Invoke-LakeChecked @('clean','memory-proofs') | Out-Host
    if (Test-Path -LiteralPath '.lake/build/lib/lean/MemoryProofs.olean') { throw 'Stale root artifact after clean' }
    if (Get-ChildItem -LiteralPath '.lake/build/lib/lean/MemoryProofs' -Recurse -File -Filter '*.olean' -ErrorAction SilentlyContinue) { throw 'Stale module after clean' }
    Write-Host 'Building MemoryProofs from source.'
    Invoke-LakeChecked @('--no-ansi','--wfail','build','MemoryProofs') | Tee-Object -FilePath '.local/build.log' | Out-Host
    Write-Host 'Checking AxiomAudit.lean in one Lean process.'
    $audit = @(Invoke-LakeChecked @('env','lean','-DwarningAsError=true','AxiomAudit.lean') | Tee-Object -FilePath '.local/last-audit.txt')
    $summary = @($audit | Select-String -Pattern '^AUDITED (\d+) public theorem declarations')
    if ($summary.Count -ne 1 -or [int]$summary[0].Matches[0].Groups[1].Value -ne $expected.public_theorem_declarations) { throw 'Unexpected audit total' }
    $loaded = @($audit | Select-String -Pattern '^LOADED MemoryProofs\.([A-Za-z0-9_]+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
    $listed = @($modules | ForEach-Object BaseName | Sort-Object -Unique)
    if (($loaded -join ',') -cne ($listed -join ',')) { throw 'Loaded modules differ from the source inventory' }
    $actual = @($audit | Select-String -Pattern "^'(MemoryProofs\.[^']+)' (?:depends on axioms|does not depend on any axioms)" |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    $selected = @(Select-String -LiteralPath 'AxiomAudit.lean' -Pattern '^#print axioms (MemoryProofs\.[^\s]+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    if (($actual -join ',') -cne ($selected -join ',') -or ($actual -join ',') -cne ($expected.individually_reported -join ',')) { throw 'Individual audit entries differ' }
    foreach ($name in $expected.entry_points) {
        if ($actual -cnotcontains $name) { throw "No individual audit for $name" }
    }
    Test-ReleaseBytes
    Write-Host $summary[0].Line
    Write-Host "PASS. $($loaded.Count) proof modules, $($actual.Count) individual reports. All three entry points checked."
} finally {
    $env:LEAN_NUM_THREADS = $previousThreads
    $env:MATHLIB_NO_CACHE_ON_UPDATE = $previousHook
    [Console]::OutputEncoding = $encoding
    Pop-Location
}

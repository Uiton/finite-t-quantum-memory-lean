#requires -Version 7.0
[CmdletBinding()]
param([switch]$FetchCache, [switch]$WriteReport)

$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$previousPath = $env:PATH
$previousCache = $env:MATHLIB_CACHE_DIR
$previousHook = $env:MATHLIB_NO_CACHE_ON_UPDATE
$previousThreads = $env:LEAN_NUM_THREADS
$utf8 = [Text.UTF8Encoding]::new($false)

function Invoke-Lake([string[]]$Arguments) {
    $lines = @(& lake @Arguments 2>&1 | ForEach-Object { $_.ToString() })
    if ($LASTEXITCODE -ne 0) {
        throw ("lake {0} failed`n{1}" -f ($Arguments -join ' '), ($lines -join "`n"))
    }
    $lines
}

Push-Location -LiteralPath $root
try {
    $localBin = Join-Path $root '.local/tool/lean-4.19.0-windows/bin'
    if ($IsWindows -and (Test-Path -LiteralPath (Join-Path $localBin 'lake.exe'))) {
        $env:PATH = $localBin + [IO.Path]::PathSeparator + $previousPath
    }
    $localCache = Join-Path $root '.local/mathcache'
    [void][IO.Directory]::CreateDirectory($localCache)
    $env:MATHLIB_CACHE_DIR = $localCache
    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    if (-not $env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '4' }

    $modules = @(Get-ChildItem -LiteralPath 'MemoryProofs' -Filter '*.lean' -File | Sort-Object Name)
    $leanFiles = @($modules) + @(Get-Item -LiteralPath 'MemoryProofs.lean','AxiomAudit.lean')
    $forbidden = '\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|opaque|unsafe)\b'
    $hits = @(Select-String -LiteralPath $leanFiles.FullName -Pattern $forbidden -CaseSensitive)
    if ($hits.Count) { throw ("Unexpected proof declaration or placeholder`n" + ($hits -join "`n")) }

    $version = (Invoke-Lake @('env','lean','--version')) | Select-Object -Last 1
    if ($version -notmatch 'version 4\.19\.0\b' -or $version -notmatch '6caaee842e94') {
        throw "The pinned lean-toolchain requires Lean 4.19.0 at 6caaee842e94. Found $version"
    }
    $manifest = Get-Content -LiteralPath 'lake-manifest.json' -Raw | ConvertFrom-Json
    $pins = [ordered]@{}
    foreach ($pkg in $manifest.packages) {
        $dir = Join-Path $root ".lake/packages/$($pkg.name)"
        $rev = & git -C $dir rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $rev -ne $pkg.rev) { throw "Revision mismatch in $($pkg.name)" }
        & git -C $dir diff --quiet HEAD --
        if ($LASTEXITCODE -ne 0) { throw "Tracked dependency edits in $($pkg.name)" }
        $pins[$pkg.name] = $rev
    }
    if ($FetchCache) {
        $imports = @(Select-String -LiteralPath $modules.FullName -Pattern '^import (Mathlib\.[A-Za-z0-9_.]+)$' |
            ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
        Invoke-Lake (@('exe','cache','get') + $imports) | Write-Host
    }

    # Rebuild just the companion. Lake package names narrow the clean to its generated outputs.
    Invoke-Lake @('clean','memory-proofs') | Write-Host
    Invoke-Lake @('--no-ansi','--wfail','build','MemoryProofs') | Write-Host
    $audit = @(Invoke-Lake @('env','lean','-DwarningAsError=true','AxiomAudit.lean'))
    $logPath = Join-Path $root '.local/last-audit.txt'
    [IO.File]::WriteAllLines($logPath, [string[]]$audit, $utf8)
    $summary = @($audit | Select-String -Pattern '^AUDITED (\d+) public theorem declarations')
    if ($summary.Count -ne 1) { throw "Missing Lean kernel dependency audit summary in $logPath" }
    $loaded = @($audit | Select-String -Pattern '^LOADED MemoryProofs\.([A-Za-z0-9_]+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
    $listed = @($modules | ForEach-Object BaseName | Sort-Object -Unique)
    if (($listed -join ',') -cne ($loaded -join ',')) { throw "The kernel audit did not load every delivered proof module. See $logPath" }
    $entries = @($audit | Select-String -Pattern "^'(MemoryProofs\.[^']+)' (?:depends on axioms|does not depend on any axioms)" |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    $expected = @(Select-String -LiteralPath 'AxiomAudit.lean' -Pattern '^#print axioms (MemoryProofs\.[^\s]+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    if (($entries -join ',') -cne ($expected -join ',')) { throw "Missing per-theorem axiom output" }
    $digests = [ordered]@{}
    $inputs = @($leanFiles) + @(Get-Item -LiteralPath 'lakefile.toml','lean-toolchain','lake-manifest.json','verify.ps1','README.md')
    foreach ($file in $inputs) {
        $key = [IO.Path]::GetRelativePath($root,$file.FullName).Replace('\','/')
        $digests[$key] = (Get-FileHash -LiteralPath $file.FullName -Algorithm SHA256).Hash.ToLowerInvariant()
    }
    $report = [ordered]@{
        status = 'pass'
        lean = '4.19.0'
        lean_commit_prefix = '6caaee842e94'
        git_dependencies = $pins
        proof_modules = $modules.Count
        public_theorem_declarations = [int]$summary[0].Matches[0].Groups[1].Value
        individually_reported = $entries
        allowed_transitive_axioms = @('propext','Classical.choice','Quot.sound')
        clean_companion_build_warnings = 0
        placeholder_scan_hits = $hits.Count
        source_sha256 = $digests
    }
    $reportPath = Join-Path $root 'verification.json'
    if ($WriteReport) {
        [IO.File]::WriteAllText($reportPath,(($report | ConvertTo-Json -Depth 6) + "`n"),$utf8)
    } elseif (Test-Path -LiteralPath $reportPath) {
        $recorded = Get-Content -LiteralPath $reportPath -Raw | ConvertFrom-Json -AsHashtable
        if ($recorded.public_theorem_declarations -ne $report.public_theorem_declarations -or
            $recorded.source_sha256.Count -ne $digests.Count) { throw 'Recorded verification inventory differs' }
        foreach ($key in $digests.Keys) {
            if ($recorded.source_sha256[$key] -cne $digests[$key]) { throw "Different source bytes in $key" }
        }
    }
    Write-Host $summary[0].Line
    Write-Host ("PASS. {0} modules, {1} individually reported results, zero warnings." -f $modules.Count,$entries.Count)
} finally {
    $env:PATH = $previousPath
    $env:MATHLIB_CACHE_DIR = $previousCache
    $env:MATHLIB_NO_CACHE_ON_UPDATE = $previousHook
    $env:LEAN_NUM_THREADS = $previousThreads
    Pop-Location
}

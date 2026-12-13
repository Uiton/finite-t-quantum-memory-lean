import Mathlib.Data.Int.Basic

namespace MemoryProofs.PacketIntegerReplay

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

inductive Arm where
  | resonant
  | suddenXX
  deriving DecidableEq

def scale : ℕ := 2^52
def order : ℕ := 42

private def factorial (n : ℕ) : ℕ :=
  (List.range n).foldl (fun p k => p*(k+1)) 1

private def bits2 (x : ℕ) : ℕ := x%2+(x/2)%2

/-- The integer matrix twice the two-spin-packet Hamiltonian. -/
def h2 (arm : Arm) (i j : ℕ) : ℤ :=
  let s := j/4
  let b := j%4
  if i=j then (2*(s+bits2 b):ℕ)
  else if (List.range 2).any (fun k =>
    i==4*(1-s)+(b ^^^ (2^k)) && (arm == .suddenXX || !(s == (b/(2^k))%2))) then 1 else 0

private def mul8 (A B : Array ℤ) : Array ℤ :=
  (List.range 64).toArray.map fun n =>
    (List.range 8).foldl (fun s k => s+A[n/8*8+k]!*B[k*8+n%8]!) 0

private def addScaled (A B : Array ℤ) (c : ℤ) : Array ℤ :=
  (List.range 64).toArray.map fun n => A[n]!+c*B[n]!

private def polynomial (arm : Arm) : Array ℤ × Array ℤ :=
  let H := (List.range 64).toArray.map fun n => h2 arm (n/8) (n%8)
  let identity : Array ℤ := (List.range 64).toArray.map fun n => if n/8=n%8 then 1 else 0
  let zero : Array ℤ := Array.replicate 64 0
  let den := 2^order*factorial order
  let state := (List.range (order+1)).foldl (fun (state : (Array ℤ × Array ℤ) × Array ℤ) k =>
    let c : ℤ := (den/(2^k*factorial k):ℕ)
    let c := if k%4=1 ∨ k%4=2 then -c else c
    let re := if k%2=0 then addScaled state.1.1 state.2 c else state.1.1
    let im := if k%2=1 then addScaled state.1.2 state.2 c else state.1.2
    ((re,im),mul8 H state.2)) ((zero,zero),identity)
  state.1

/-- Integer lower masses, with the squared-modulus padding removed
before Gibbs averaging. All four Gibbs weights share denominator 256. -/
def pairKernel (arm : Arm) : Array ℕ :=
  let (re,im) := polynomial arm
  let pd := (2^order*factorial order)^2
  let rn := 4^(order+1)
  let rd := factorial (order+1)
  let ed := rd^2
  let en := rn*(2*rd+rn)
  (List.range 8).toArray.map fun n =>
    let s := n/4
    let flip := n%4
    let num := (List.range 4).foldl (fun acc b =>
      let j := 4*s+b
      let i := 4*(s ^^^ (bits2 flip%2))+(flip ^^^ b)
      let idx := 8*i+j
      let p := (re[idx]!^2+im[idx]!^2).toNat
      acc+15^(2-bits2 b)*(p*ed-en*pd)) 0
    num*scale/(256*pd*ed)

private def initial : Array ℕ :=
  (List.range 256).toArray.map fun x =>
    if x=0 then 3*scale/4 else if x=16 then scale/4 else 0

/-- The eight-bit permutation of the two clean reference banks. -/
def pulseMask (odd : Bool) (x : ℕ) : ℕ :=
  x ^^^ (if odd then x/16 else (x%16)*16)

private def pulse (law : Array ℕ) (n : ℕ) : Array ℕ :=
  (List.range 256).toArray.map fun x => law[pulseMask (n%2==1) x]!

private def addPair (kernel law : Array ℕ) (k : ℕ) : Array ℕ :=
  let nums := (List.range 256).foldl (fun out x =>
    let s := bits2 (x/(2^k))%2
    (List.range 4).foldl (fun out flip =>
      let y := x ^^^ (flip*2^k)
      out.set! y (out[y]!+law[x]!*kernel[4*s+flip]!)) out) (Array.replicate 256 0)
  nums.map (· / scale)

/-- The finite-control decoder regards zero logical parity as success. -/
def decoded (x : ℕ) : Bool :=
  (x/2)%2==(x/8)%2 && (x/32)%2==(x/128)%2

/-- A certificate row stores the outward-rounded diamond endpoints,
missing mass and the success/failure lower masses, in that order. -/
def row (law : Array ℕ) (n holds : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let total := law.foldl (· + ·) 0
  let ok := (List.range 256).foldl (fun acc x => if decoded x then acc+law[x]! else acc) 0
  let fail := total-ok
  let δ := 2*(holds*8*4096+n*(3*4096+8))*(scale/(4096^2))
  let decimalScale := 10^8
  ((2*fail-δ)*decimalScale/scale,
    (min (2*scale) (2*(scale-ok)+δ)*decimalScale+scale-1)/scale,
    scale-total,ok,fail)

/-- The exact integer analog of the 16-layer pulse/hold replay. -/
def trace (kernel : Array ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 16).foldl (fun (state : Array ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) step =>
    let n := step+1
    let hot := pulse state.1 n
    let cold := [0,2,4,6].foldl (addPair kernel) hot
    (cold,row cold n n :: row hot n step :: state.2)) (initial,[])).2.reverse

end MemoryProofs.PacketIntegerReplay

namespace MemoryProofs.PacketIntegerReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def published_resonant : Array ℕ := #[4377224921466492,59395182214599,59395182214599,7584341474804,2714159819457702,890927733218994,890927733218994,7584341474804]
def published_resonant_trace : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0,146580,0,4503599627370496,0),
  (26797007,27871417,176,3888087890320976,615511737049344),
  (26650427,28017997,176,3888087890320976,615511737049344),
  (41942379,44091198,692,3534947663975399,968651963394405),
  (41795799,44237778,692,3534947663975399,968651963394405),
  (54138237,57361467,1223,3248224562101447,1255375065267826),
  (53991658,57508047,1223,3248224562101447,1255375065267826),
  (64754716,69052355,1756,2997065943313596,1506533684055144),
  (64608136,69198935,1756,2997065943313596,1506533684055144),
  (72890672,78262720,2281,2801763731844141,1701835895524074),
  (72744092,78409300,2281,2801763731844141,1701835895524074),
  (79910071,86356529,2793,2631604129467468,1871995497900235),
  (79763491,86503109,2793,2631604129467468,1871995497900235),
  (86215070,93735937,3331,2477531412691804,2026068214675361),
  (86068490,93882517,3331,2477531412691804,2026068214675361),
  (91499650,100094927,3845,2346436466370476,2157163160996175),
  (91353070,100241507,3845,2346436466370476,2157163160996175),
  (96199604,105869290,4349,2228506142914020,2275093484452127),
  (96053024,106015870,4349,2228506142914020,2275093484452127),
  (100495484,111239580,4854,2119674732711537,2383924894654105),
  (100348905,111386160,4854,2119674732711537,2383924894654105),
  (104151483,115969988,5374,2025252188607858,2478347438757264),
  (104004903,116116568,5374,2025252188607858,2478347438757264),
  (107422858,120315773,5892,1939490590962494,2564109036402110),
  (107276278,120462353,5892,1939490590962494,2564109036402110),
  (110422001,124389326,6414,1859859116918068,2643740510446014),
  (110275422,124535905,6414,1859859116918068,2643740510446014),
  (112965341,128007075,6935,1790491417422091,2713108209941470),
  (112818761,128153655,6935,1790491417422091,2713108209941470),
  (115233244,131349387,7453,1727326009081952,2776273618281091),
  (115086664,131495967,7453,1727326009081952,2776273618281091),
  (117305027,134495579,7955,1668576841617567,2835022785744974)]

def published_suddenXX : Array ℕ := #[3157075339853125,578538209779290,578538209779290,189447867958788,2695534405672147,809308676869779,809308676869779,189447867958788]
def published_suddenXX_trace : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0,146580,0,4503599627370496,0),
  (98979283,100053694,193,2262687528530828,2240912098839475),
  (98832703,100200273,193,2262687528530828,2240912098839475),
  (133064991,135213811,688,1483048840823736,3020550786546072),
  (132918411,135360391,688,1483048840823736,3020550786546072),
  (144031625,147254855,1212,1224005416971240,3279594210398044),
  (143885046,147401435,1212,1224005416971240,3279594210398044),
  (146460199,150757838,1734,1157222028221233,3346377599147529),
  (146313619,150904418,1734,1157222028221233,3346377599147529),
  (146884067,152256116,2266,1135580588136986,3368019039231244),
  (146737487,152402695,2266,1135580588136986,3368019039231244),
  (146658441,153104899,2785,1128564458246944,3375035169120767),
  (146511861,153251479,2785,1128564458246944,3375035169120767),
  (146202234,153723101,3300,1126740560140888,3376859067226308),
  (146055654,153869681,3300,1126740560140888,3376859067226308),
  (145690776,154286053,3833,1126160795432829,3377438831933834),
  (145544196,154432632,3833,1126160795432829,3377438831933834),
  (145161944,154831631,4359,1125972248416582,3377627378949555),
  (145015364,154978210,4359,1125972248416582,3377627378949555),
  (144626944,155371039,4886,1125922615481816,3377677011883794),
  (144480364,155517619,4886,1125922615481816,3377677011883794),
  (144090433,155908938,5412,1125906990471135,3377692636893949),
  (143943853,156055518,5412,1125906990471135,3377692636893949),
  (143553455,156446370,5955,1125901883038341,3377697744326200),
  (143406875,156592949,5955,1125901883038341,3377697744326200),
  (143016310,156983635,6492,1125900525260791,3377699102103213),
  (142869731,157130214,6492,1125900525260791,3377699102103213),
  (142479125,157520858,7010,1125900100509315,3377699526854171),
  (142332545,157667438,7010,1125900100509315,3377699526854171),
  (141941926,158058069,7537,1125899961108489,3377699666254470),
  (141795346,158204649,7537,1125899961108489,3377699666254470),
  (141404723,158595276,8069,1125899923786870,3377699703575557)]
/-- Recalculate both packet kernels and compare all 64 pulse and hold
rows with the accompanying integer certificate. -/
def checkPublished : Bool :=
  decide (pairKernel .resonant = published_resonant) &&
  decide (pairKernel .suddenXX = published_suddenXX) &&
  decide (trace published_resonant = published_resonant_trace) &&
  decide (trace published_suddenXX = published_suddenXX_trace)

#eval show IO Unit from
  unless checkPublished do
    throw (IO.userError "The exact 42nd-order integer replay differs from the published certificate")

end MemoryProofs.PacketIntegerReplay

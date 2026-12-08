import Std

/-! Signed odd windows for a clamped RFC 8032 scalar, without a torsion offset.
    All scalar equalities and bounds use unbounded integers. The free-bit position
    s starts at RFC bit i=3+s, so t is 2^(i−3). Widths are positive natural
    numbers. The final theorem about a curve coordinate states its
    geometric hypothesis explicitly. -/
set_option maxRecDepth 8192
namespace Zastava.ClampedWindows

local macro "window_ring" : tactic =>
  `(tactic| (simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
    Int.neg_mul, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] <;> omega))

def L : Int := 2^252 + 27742317777372353535851937790883648493
def K : Int := 2^254 + 2^253
def C : Int := K - 4
def acc (t u : Int) : Int := K - 4*t + 8*u
def row (t R j : Int) : Int := 4*t*(2*j+1-R)

theorem originalPrefix (t u : Int) : C+8*u-4*(t-1) = acc t u := by
  unfold C acc
  window_ring

theorem initialBounds : 5*L < C ∧ C < 6*L := by decide

theorem initialNonzero : ¬ L ∣ C := by
  intro ⟨k, hk⟩
  have hl : 0 ≤ L := by decide
  obtain ⟨lo, hi⟩ := initialBounds
  by_cases h : k ≤ 5
  · have le := Int.mul_le_mul_of_nonneg_left h hl
    rw [Int.mul_comm L 5] at le
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show 6 ≤ k by omega) hl
    rw [Int.mul_comm L 6] at le
    omega

private theorem twiceProduct (t j : Int) : (4*t)*(2*j) = 8*(t*j) := by
  calc (4*t)*(2*j) = (4*2)*(t*j) := by ac_rfl
       _ = 8*(t*j) := rfl

theorem rowAdd (t R u j : Int) :
    acc t u + row t R j = acc (t*R) (u+t*j) := by
  unfold acc row
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one, twiceProduct, Int.mul_assoc 4 t R]
  omega

theorem rowSubtract (t R u j : Int) :
    acc t u - row t R j = acc (t*R) (u+t*(R-1-j)) := by
  unfold acc row
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one, twiceProduct, Int.mul_assoc 4 t R]
  omega

theorem prefixRange {t R u j : Int} (ht : 0 < t)
    (hu : 0 ≤ u ∧ u < t) (hj : 0 ≤ j ∧ j < R) :
    0 ≤ u+t*j ∧ u+t*j < t*R := by
  have prod := Int.mul_nonneg (Int.le_of_lt ht) hj.1
  have bound := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ R by omega) (Int.le_of_lt ht)
  rw [Int.mul_add, Int.mul_one] at bound
  omega

/-- Every post-window candidate is strictly within one positive eight-order interval. -/
theorem accRange {t u : Int} (ht : 2 ≤ t ∧ t ≤ 2^251) (hu : 0 ≤ u ∧ u < t)
    (even : ∃ h : Int, t = 2*h) :
    0 < acc t u ∧ acc t u < 2^255 ∧ 8 ∣ acc t u := by
  obtain ⟨h, rfl⟩ := even
  unfold acc K
  refine ⟨by omega, by omega, ?_⟩
  refine ⟨2^251+2^250-h+u, ?_⟩
  omega

/-- The clamped extrema hold for both choices, including the reflected digit. -/
theorem exactBounds {t R u j : Int} (ht : 0 < t)
    (hu : 0 ≤ u ∧ u < t) (hj : 0 ≤ j ∧ j < R) (top : t*R ≤ 2^251) :
    2^254 ≤ acc t u + row t R j ∧ acc t u + row t R j ≤ 2^255-8 ∧
    2^254 ≤ acc t u - row t R j ∧ acc t u - row t R j ≤ 2^255-8 := by
  have h := prefixRange ht hu hj
  have h' := prefixRange ht hu (R:=R) (j:=R-1-j) (by omega)
  rw [rowAdd, rowSubtract]
  unfold acc K
  omega

theorem eightOrder : (2:Int)^255 < 8*L := by decide

theorem positiveEightNonzero {x : Int} (pos : 0 < x) (hi : x < 8*L)
    (h8 : 8 ∣ x) : ¬ L ∣ x := by
  obtain ⟨d, hd⟩ := h8
  intro ⟨q, hq⟩
  have hl : 0 ≤ L := by decide
  have qpos : 0 < q := by
    apply Int.lt_of_not_ge
    intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show q ≤ 0 by omega) hl
    simp only [Int.mul_zero] at h
    omega
  have qhi : q < 8 := by
    apply Int.lt_of_not_ge
    intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show 8 ≤ q by omega) hl
    rw [Int.mul_comm L 8] at h
    omega
  have hrem := congrArg (fun z : Int => z % 8) (hd.symm.trans hq)
  change (8*d)%8 = (L*q)%8 at hrem
  rw [Int.mul_emod, Int.mul_emod L q, show L%8=5 by decide] at hrem
  omega

theorem tableBounds {t R j : Int} (ht : 0 < t) (hj : 0 ≤ j ∧ j < R)
    (top : t*R ≤ 2^251) :
    -(2^253-4) ≤ row t R j ∧ row t R j ≤ 2^253-4 := by
  have tn : 0 ≤ 4*t := by omega
  have low := Int.mul_le_mul_of_nonneg_left (show 1-R ≤ 2*j+1-R by omega) tn
  have high := Int.mul_le_mul_of_nonneg_left (show 2*j+1-R ≤ R-1 by omega) tn
  have l : 4*t*(1-R)=4*t-4*(t*R) := by window_ring
  have h : 4*t*(R-1)=4*(t*R)-4*t := by window_ring
  rw [l] at low
  rw [h] at high
  unfold row
  omega

/-- The table point is nonidentity, including the first and the short final windows.
    Its scalar is a nonzero multiple of four with absolute value strictly below 2L. -/
theorem tableNonzero {t R j : Int} (ht : 0 < t) (hj : 0 ≤ j ∧ j < R)
    (top : t*R ≤ 2^251) (even : ∃ h : Int, R=2*h) : ¬ L ∣ row t R j := by
  have bounds := tableBounds ht hj top
  have orderBound : (2:Int)^253-4 < 2*L := by decide
  have hn : row t R j ≠ 0 := by
    obtain ⟨h, hh⟩ := even
    exact Int.mul_ne_zero (show 4*t ≠ 0 by omega) (show 2*j+1-R ≠ 0 by omega)
  have four : 4 ∣ row t R j := ⟨t*(2*j+1-R), by unfold row; window_ring⟩
  intro ⟨q, hq⟩
  have hl : 0 ≤ L := by decide
  have qlo : -2 < q := by
    apply Int.lt_of_not_ge
    intro bad
    have h := Int.mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hl
    have e : L*(-2) = -(2*L) := by window_ring
    rw [e] at h
    omega
  have qhi : q < 2 := by
    apply Int.lt_of_not_ge
    intro bad
    have h := Int.mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) hl
    rw [Int.mul_comm L 2] at h
    omega
  obtain ⟨d, hd⟩ := four
  have hrem := congrArg (fun z : Int => z % 4) (hd.symm.trans hq)
  change (4*d)%4 = (L*q)%4 at hrem
  rw [Int.mul_emod, Int.mul_emod L q, show L%4=1 by decide] at hrem
  have zero : q=0 := by omega
  rw [zero, Int.mul_zero] at hq
  exact hn hq

/-- The two exclusion conditions are distinct. A chord with operands [n]B and [m]B
    degenerates when the scalars coincide or are negatives modulo the point order. -/
structure ChordSafe (n m : Int) : Prop where
  accumulator : ¬ L ∣ n
  table : ¬ L ∣ m
  addRange : 0 < n+m ∧ n+m < 2^255 ∧ 8 ∣ n+m
  subRange : 0 < n-m ∧ n-m < 2^255 ∧ 8 ∣ n-m
  notOpposite : ¬ L ∣ n+m
  notEqual : ¬ L ∣ n-m

theorem step {t R u j : Int} (ht : 0 < t) (hu : 0 ≤ u ∧ u < t)
    (hj : 0 ≤ j ∧ j < R) (top : t*R ≤ 2^251) (even : ∃ h : Int, R=2*h)
    (cur : ¬ L ∣ acc t u) : ChordSafe (acc t u) (row t R j) := by
  have hr : 2 ≤ R := by obtain ⟨k, hk⟩ := even; omega
  have prod : 2 ≤ t*R := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) (show 0 ≤ R by omega)
    rw [Int.one_mul] at h
    omega
  have prodEven : ∃ h : Int, t*R=2*h := by
    obtain ⟨h, rfl⟩ := even
    exact ⟨t*h, by window_ring⟩
  have add := accRange ⟨prod,top⟩ (prefixRange ht hu hj) prodEven
  have sub := accRange ⟨prod,top⟩ (prefixRange ht hu (j:=R-1-j) (by omega)) prodEven
  rw [← rowAdd] at add
  rw [← rowSubtract] at sub
  exact ⟨cur, tableNonzero ht hj top even, add, sub,
    positiveEightNonzero add.1 (Int.lt_trans add.2.1 eightOrder) add.2.2,
    positiveEightNonzero sub.1 (Int.lt_trans sub.2.1 eightOrder) sub.2.2⟩

structure Window where
  width : Nat
  positive : 0 < width
  digit : Fin (2^width)

def bits : List Window → Nat
  | [] => 0
  | w::ws => w.width + bits ws

/-- Ordinary little-endian mixed-radix encoding of the low 251 free bits. -/
def packed : List Window → Nat
  | [] => 0
  | w::ws => w.digit.val + 2^w.width * packed ws

def scale (s : Nat) : Int := (2:Int)^s
def value (w : Window) : Int := w.digit.val

private theorem castTwo : ((2 : Nat) : Int) = (2 : Int) := by decide

theorem scaleAdd (s w : Nat) : scale (s+w) = scale s * scale w :=
by
  have h := congrArg (fun x : Nat => (x:Int)) (Nat.pow_add 2 s w)
  simpa only [scale, Int.natCast_mul, Int.natCast_pow, castTwo] using h

theorem scaleBound {s : Nat} (h : s ≤ 251) : scale s ≤ 2^251 := by
  have bound : ((2^s:Nat):Int) ≤ ((2^251:Nat):Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simpa only [Int.natCast_pow, castTwo, scale] using bound

theorem scaleEven {s : Nat} (hs : 0 < s) : ∃ k : Int, scale s = 2*k := by
  cases s with
  | zero => omega
  | succ k => exact ⟨scale k, by unfold scale; rw [Int.pow_succ, Int.mul_comm]⟩

/-- Invertibility of two modulo L follows from the actual odd order, without
    a primality oracle. This applies to every power-of-two positional factor. -/
theorem cancelTwo (x : Int) : L ∣ 2*x ↔ L ∣ x := by
  constructor
  · intro ⟨k, hk⟩
    let inv : Int := (L+1)/2
    have h : 2*inv=L+1 := by decide
    refine ⟨inv*k-x, ?_⟩
    calc
      x = (2*inv-L)*x := by rw [show 2*inv-L=1 by omega, Int.one_mul]
      _ = inv*(2*x)-L*x := by window_ring
      _ = L*(inv*k-x) := by rw [hk]; window_ring
  · intro ⟨k, hk⟩
    exact ⟨2*k, by rw [hk]; window_ring⟩

theorem cancelScale (s : Nat) (x : Int) : L ∣ scale s*x ↔ L ∣ x := by
  induction s with
  | zero => simp [scale]
  | succ k ih =>
    have h : scale (k+1)*x=2*(scale k*x) := by
      unfold scale
      rw [Int.pow_succ]
      window_ring
    rw [h, cancelTwo, ih]

theorem rowDivisibility (s : Nat) (R j : Int) :
    L ∣ row (scale s) R j ↔ L ∣ 2*j+1-R := by
  have e : row (scale s) R j = scale (s+2)*(2*j+1-R) := by
    rw [scaleAdd, show scale 2=4 by decide]
    unfold row
    window_ring
  rw [e, cancelScale]

theorem coefficientOdd {R : Int} (even : ∃ h : Int, R=2*h) (j : Int) :
    (2*j+1-R)%2=1 := by obtain ⟨h, rfl⟩ := even; omega

theorem coefficientRange {R j : Int} (hj : 0 ≤ j ∧ j < R) (top : R ≤ 2^251) :
    -L < 2*j+1-R ∧ 2*j+1-R < L := by
  have : (2:Int)^251 < L := by decide
  omega

theorem signedOrder {h j : Int} (digit : 0 ≤ j ∧ j < 2*h) :
    (j < h → 2*j+1-2*h = -(2*(h-1-j)+1) ∧ 0 ≤ h-1-j ∧ h-1-j < h) ∧
    (h ≤ j → 2*j+1-2*h = 2*(j-h)+1 ∧ 0 ≤ j-h ∧ j-h < h) := by omega

theorem oneBitWindow (t : Int) : row t 2 0 = -(4*t) ∧ row t 2 1=4*t := by
  unfold row
  constructor <;> window_ring

theorem digitRange (w : Window) : 0 ≤ value w ∧ value w < scale w.width := by
  have h : (w.digit.val:Int) < ((2^w.width:Nat):Int) := Int.ofNat_lt.mpr w.digit.isLt
  exact ⟨(by unfold value; omega), by simpa only [Int.natCast_pow, castTwo, value, scale] using h⟩

theorem packedCons (w : Window) (ws : List Window) :
    ((packed (w::ws):Nat):Int) = value w + scale w.width * (packed ws:Int) := by
  simp only [packed, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, castTwo, value, scale]

/-- Each recursive call uses the actual signed row and advances the position by that
    window's width. The empty case identifies the final scalar with the original input. -/
def Trace (target : Int) : List Window → Nat → Int → Int → Prop
  | [], s, u, n =>
      s=251 ∧ u=target ∧ n=2^254+8*target ∧ ¬ L ∣ n
  | w::ws, s, u, n =>
      let t := scale s
      let m := row t (scale w.width) (value w)
      ChordSafe n m ∧ Trace target ws (s+w.width) (u+t*value w) (n+m)

theorem traceFrom (ws : List Window) (s : Nat) (u n target : Int)
    (covered : s + bits ws = 251) (prefixBound : 0 ≤ u ∧ u < scale s)
    (current : n=acc (scale s) u) (currentNZ : ¬ L ∣ n)
    (targetEq : target=u+scale s*(packed ws:Int)) :
    Trace target ws s u n := by
  induction ws generalizing s u n with
  | nil =>
    simp only [bits, Nat.add_zero] at covered
    simp only [packed, Int.natCast_zero, Int.mul_zero, Int.add_zero] at targetEq
    subst s
    subst target
    exact ⟨rfl, rfl, by unfold acc scale K at current; omega, currentNZ⟩
  | cons w ws ih =>
    simp only [bits] at covered
    have next : s+w.width+bits ws=251 := by omega
    have top := scaleBound (show s+w.width ≤ 251 by omega)
    rw [scaleAdd] at top
    have ht : 0 < scale s := by
      have h := Int.ofNat_lt.mpr (Nat.two_pow_pos s)
      simpa only [scale, Int.natCast_zero, Int.natCast_pow, castTwo] using h
    subst n
    have safe := step ht prefixBound (digitRange w) top (scaleEven w.positive) currentNZ
    refine ⟨safe, ih (s+w.width) (u+scale s*value w) _ next ?_ ?_ safe.notOpposite ?_⟩
    · rw [scaleAdd]
      exact prefixRange ht prefixBound (digitRange w)
    · rw [scaleAdd, rowAdd]
    · rw [packedCons] at targetEq
      rw [scaleAdd, targetEq]
      window_ring

/-- Every list of positive-width windows summing to 251, with every choice of
    in-range unsigned digits, satisfies both chord exclusions at every visited row. -/
theorem everyPartition (ws : List Window) (covered : bits ws=251) :
    Trace (packed ws:Int) ws 0 0 C := by
  apply traceFrom
  · simpa only [Nat.zero_add] using covered
  · decide
  · rfl
  · exact initialNonzero
  · simp [scale]

abbrev Width := {w : Nat // 0 < w}

def totalWidth : List Width → Nat
  | [] => 0
  | w::ws => w.val+totalWidth ws

/-- Extract the low window first, then continue with the unsigned quotient. -/
def fromScalar : List Width → Nat → List Window
  | [], _ => []
  | w::ws, x =>
      let r := 2^w.val
      { width:=w.val, positive:=w.property,
        digit:=⟨x%r, Nat.mod_lt _ (Nat.two_pow_pos w.val)⟩ } :: fromScalar ws (x/r)

theorem extractedWidth (ws : List Width) (x : Nat) :
    bits (fromScalar ws x)=totalWidth ws := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => simp only [fromScalar, bits, totalWidth, ih]

theorem extractedValue (ws : List Width) (x : Nat) (fits : x < 2^(totalWidth ws)) :
    packed (fromScalar ws x)=x := by
  induction ws generalizing x with
  | nil => simp only [totalWidth, Nat.pow_zero] at fits; simp [fromScalar, packed]; omega
  | cons w ws ih =>
    have remainderFits : x / 2^w.val < 2^totalWidth ws := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w.val)).2
      rw [totalWidth, Nat.pow_add] at fits
      simpa only [Nat.mul_comm] using fits
    simp only [fromScalar, packed, ih _ remainderFits]
    exact Nat.mod_add_div x (2^w.val)

/-- Every 251-bit input and every contiguous layout of positive widths over
    RFC bits 3 through 253, with both chord alternatives at every selected row. -/
theorem everyClampedInput (ws : List Width) (covered : totalWidth ws=251)
    (x : Nat) (fits : x < 2^251) :
    Trace (x:Int) (fromScalar ws x) 0 0 C := by
  have h := everyPartition (fromScalar ws x) ((extractedWidth ws x).trans covered)
  rwa [extractedValue ws x (by simpa only [covered] using fits)] at h

/-- Conversely, every scalar integer with the RFC fixed high/low bits comes
    from the input above. SHA-512 and byte-level circuit parsing are separate. -/
theorem everyPrunedScalar (ws : List Width) (covered : totalWidth ws=251)
    (n : Nat) (high : 2^254 ≤ n) (top : n < 2^255) (low : 8 ∣ n) :
    ∃ x : Nat, x < 2^251 ∧ n=2^254+8*x ∧ Trace (x:Int) (fromScalar ws x) 0 0 C := by
  obtain ⟨k, hk⟩ := low
  let x := (n-2^254)/8
  have fits : x < 2^251 := by unfold x; omega
  exact ⟨x, fits, by unfold x; omega, everyClampedInput ws covered x fits⟩

/-- Conditional connection to the curve. The implementation must separately
    justify the scalar action's order, the chosen affine coordinate's fibres
    on nonidentity points, and the correctness of its field formulas. -/
theorem chordCoordinate {P F : Type} (point : Int → P) (coord : P → F)
    (order : ∀ a b, point a=point b ↔ L ∣ a-b)
    (fibres : ∀ a b, point a≠point 0 → point b≠point 0 →
      coord (point a)=coord (point b) → point a=point b ∨ point a=point (-b))
    {n m : Int} (safe : ChordSafe n m) :
    point n≠point 0 ∧ point m≠point 0 ∧ coord (point n)≠coord (point m) := by
  have hn : point n≠point 0 := by
    intro eq
    exact safe.accumulator (by simpa only [Int.sub_zero] using (order n 0).mp eq)
  have hm : point m≠point 0 := by
    intro eq
    exact safe.table (by simpa only [Int.sub_zero] using (order m 0).mp eq)
  refine ⟨hn, hm, ?_⟩
  intro eq
  rcases fibres n m hn hm eq with same | opposite
  · exact safe.notEqual ((order n m).mp same)
  · exact safe.notOpposite (by simpa only [Int.sub_neg] using (order n (-m)).mp opposite)

/-- Scaled Montgomery coordinates use the actual Ed25519 modulus and beta.
    These congruences accept any integer representatives of the field elements. -/
def p : Int := 2^255-19
def beta : Int := -486664
private def invBeta : Int := 48622118134990737876000971627155312629249463862859477265631595620685079749060
private def betaQuot : Int := (invBeta*beta-1)/p
private theorem betaBezout : invBeta*beta=1+p*betaQuot := by decide

private theorem cancelBeta {z : Int} (hz : p ∣ beta*z) : p ∣ z := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨invBeta*a-betaQuot*z, ?_⟩
  calc z = (invBeta*beta-p*betaQuot)*z := by rw [betaBezout]; simp
       _ = invBeta*(beta*z)-p*(betaQuot*z) := by window_ring
       _ = p*(invBeta*a-betaQuot*z) := by rw [ha]; window_ring

/-- The inverse coordinate map at the subgroup endpoint has two nonzero
    denominators. The curve/group input is that the point is distinct from
    the order-two Edwards point, hence y is not -1. -/
theorem endpointDenominators {X Y x y : Int} (nt : ¬ p ∣ 1+y)
    (xu : p ∣ X*(1-y)-beta*(1+y)) (yx : p ∣ x*Y-beta*X) :
    (¬ p ∣ X+beta) ∧ (¬ p ∣ Y) := by
  obtain ⟨d, hd⟩ := xu
  have xnz : ¬ p ∣ X := by
    rintro ⟨a, ha⟩
    apply nt ∘ cancelBeta
    refine ⟨a*(1-y)-d, ?_⟩
    calc beta*(1+y) = X*(1-y)-(X*(1-y)-beta*(1+y)) := by omega
         _ = p*(a*(1-y)-d) := by rw [hd, ha]; window_ring
  constructor
  · rintro ⟨a, ha⟩
    have small : ¬ p ∣ 2*beta := by decide
    apply small
    refine ⟨a*(1-y)-d, ?_⟩
    calc 2*beta = (X+beta)*(1-y)-(X*(1-y)-beta*(1+y)) := by window_ring
         _ = p*(a*(1-y)-d) := by rw [hd, ha]; window_ring
  · rintro ⟨a, ha⟩
    obtain ⟨d', hd'⟩ := yx
    apply xnz ∘ cancelBeta
    refine ⟨x*a-d', ?_⟩
    calc beta*X = x*Y-(x*Y-beta*X) := by omega
         _ = p*(x*a-d') := by rw [hd', ha]; window_ring

/-- The inverse y equation follows directly from the forward coordinate map. -/
theorem endpointY {X y : Int} (xu : p ∣ X*(1-y)-beta*(1+y)) :
    p ∣ (X-beta)-y*(X+beta) := by
  rw [show (X-beta)-y*(X+beta)=X*(1-y)-beta*(1+y) by window_ring]
  exact xu

/-- A nonzero unsigned digit licenses the same affine chord. The caller
    holds its accumulator on digit zero. t is the radix of the low prefix. -/
theorem unsignedNonzeroStep {t R u j : Int} (ht : 0 < t)
    (hu : 0 ≤ u ∧ u < t) (hj : 0 < j ∧ j < R) (top : t*R ≤ 2^251) :
    ChordSafe (2^254+8*u) (8*(t*j)) := by
  have pref := prefixRange ht hu (show 0 ≤ j ∧ j < R by omega)
  have dig : 0 < t*j := Int.mul_pos ht hj.1
  have rng {v : Int} (hp : 0 < v) (hb : v < 2^255) (hd : 8 ∣ v) : ¬ L ∣ v :=
    positiveEightNonzero hp (Int.lt_trans hb eightOrder) hd
  have n8 : 8 ∣ (2^254+8*u) := ⟨2^251+u, by omega⟩
  have m8 : 8 ∣ (8*(t*j)) := ⟨t*j, rfl⟩
  have a8 : 8 ∣ (2^254+8*u+8*(t*j)) := ⟨2^251+u+t*j, by omega⟩
  have b8 : 8 ∣ (2^254+8*u-8*(t*j)) := ⟨2^251+u-t*j, by omega⟩
  exact ⟨rng (by omega) (by omega) n8, rng (by omega) (by omega) m8,
    ⟨by omega, by omega, a8⟩, ⟨by omega, by omega, b8⟩,
    rng (by omega) (by omega) a8, rng (by omega) (by omega) b8⟩

end Zastava.ClampedWindows

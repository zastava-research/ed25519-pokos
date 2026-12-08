import Std
/-! Kernel-checked algebra used by the fixed-position RFC 8032 construction.
    The group and subgroup laws are hypotheses. No elliptic-curve implementation is assumed
    verified by this file. Integer lemmas use unbounded integers. -/
set_option maxRecDepth 8192
namespace Zastava

structure GroupLaws (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  addZero : ∀ a, add a zero = a
  addNeg : ∀ a, add a (neg a) = zero

structure SubgroupLaws {A : Type} (g : GroupLaws A) where
  mem : A → Prop
  zeroMem : mem g.zero
  addMem : ∀ {a b}, mem a → mem b → mem (g.add a b)
  negMem : ∀ {a}, mem a → mem (g.neg a)

variable {A : Type} {g : GroupLaws A} (H : SubgroupLaws g)

theorem disjoint {t h q : A} (outside : ¬ H.mem t) (inside : H.mem h)
    (entry : H.mem q) : g.add t h ≠ q := by
  intro eq
  apply outside
  have recover : t = g.add q (g.neg h) := calc
    t = g.add t g.zero := (g.addZero t).symm
    _ = g.add t (g.add h (g.neg h)) := by rw [g.addNeg]
    _ = g.add (g.add t h) (g.neg h) := (g.assoc t h (g.neg h)).symm
    _ = g.add q (g.neg h) := by rw [eq]
  rw [recover]
  exact H.addMem entry (H.negMem inside)

theorem chordInputs {t h q : A} (outside : ¬ H.mem t) (inside : H.mem h)
    (entry : H.mem q) :
    g.add t h ≠ q ∧ g.add t h ≠ g.neg q ∧ g.add t h ≠ g.zero :=
  ⟨disjoint H outside inside entry, disjoint H outside inside (H.negMem entry),
    disjoint H outside inside H.zeroMem⟩

theorem additionOnlyLoop (t h : A) (inside : H.mem h) (rows : List A)
    (table : ∀ q ∈ rows, H.mem q) :
    ∃ h', H.mem h' ∧ rows.foldl g.add (g.add t h) = g.add t h' := by
  induction rows generalizing h with
  | nil => exact ⟨h, inside, rfl⟩
  | cons q qs ih =>
    have hq : H.mem q := table q (by simp)
    have rest : ∀ u ∈ qs, H.mem u := by
      intro u hu
      exact table u (by simp [hu])
    simp only [List.foldl_cons, g.assoc]
    exact ih (g.add h q) (H.addMem inside hq) rest

/-- Each pair is (radix, unsigned digit). t is half the current positional weight. -/
def unsigned : List (Int × Int) → Int → Int
  | [], _ => 0
  | (r,d)::ds, t => 2*t*d + unsigned ds (t*r)

def signed : List (Int × Int) → Int → Int
  | [], _ => 0
  | (r,d)::ds, t => t*(2*d+1-r) + signed ds (t*r)

def radixProduct : List (Int × Int) → Int
  | [] => 1
  | (r,_)::ds => r*radixProduct ds

theorem windowTelescopes (digits : List (Int × Int)) (t : Int) :
    unsigned digits t = signed digits t + t*radixProduct digits - t := by
  induction digits generalizing t with
  | nil => simp [unsigned, signed, radixProduct]
  | cons p ds ih =>
    obtain ⟨r,d⟩ := p
    simp only [unsigned,signed,radixProduct]
    rw [ih (t*r)]
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
    have h₁ : t*(2*d) = 2*t*d := by ac_rfl
    have h₂ : (t*r)*radixProduct ds = t*(r*radixProduct ds) := by ac_rfl
    rw [h₁, h₂]
    omega

theorem clampedOffset (digits : List (Int × Int)) (covered : radixProduct digits = 2^251) :
    2^254 + unsigned digits 4 = (2^254 + 2^253 - 4) + signed digits 4 := by
  rw [windowTelescopes, covered]
  omega

def P : Int := 2^255 - 19
def L : Int := 2^252 + 27742317777372353535851937790883648493

/-- Clamping is injective into the prime-order group modulo its order. -/
theorem clampedInjective (i j k : Int) (hi : 0 ≤ i ∧ i < 2^251)
    (hj : 0 ≤ j ∧ j < 2^251) (same : 8*(i-j) = L*k) : i=j := by
  have hl : 0 < L := by decide
  have lower : -L < i-j := by unfold L; omega
  have upper : i-j < L := by unfold L; omega
  have hiK : k < 8 := by
    apply Int.lt_of_not_ge
    intro hk
    have low := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hl)
    have high := Int.mul_lt_mul_of_pos_left upper (by decide : (0:Int)<8)
    rw [same, Int.mul_comm 8 L] at high
    omega
  have loK : -8 < k := by
    apply Int.lt_of_not_ge
    intro hk
    have high := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hl)
    have low := Int.mul_lt_mul_of_pos_left lower (by decide : (0:Int)<8)
    rw [same] at low
    have neg : (8:Int)*(-L) = L*(-8) := by rw [Int.mul_neg, Int.mul_neg, Int.mul_comm 8 L]
    rw [neg] at low
    omega
  have rem := congrArg (fun z : Int => z % 8) same
  change (8*(i-j))%8 = (L*k)%8 at rem
  rw [Int.mul_emod, Int.mul_emod L k, show L%8=5 by decide] at rem
  have small : 0 ≤ k%8 ∧ k%8 < 8 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have kz : k=0 := by
    clear same hi hj hl lower upper
    omega
  rw [kz, Int.mul_zero] at same
  omega

/-- A folded product differs from the original integer by an explicit multiple of p. -/
theorem productFold (lo hi : Int) : lo + 2^256 * hi = lo + 38*hi + (2*P)*hi := by
  unfold P
  omega

/-- This covers five-limb checks even when the circuit computes only the low limb of 19e.
    The uniform bound also covers the endpoint with a one-limb curve coefficient. -/
theorem lowWordQuotient (a b e : Int) (ha : a < 2^278) (hb : 0 ≤ b) (he : 0 ≤ e)
    (eq : a + (19*e) % (2^64) = b + (2^255)*e) :
    e < 2^24 ∧ 19*e < 2^64 ∧ a-b=P*e := by
  have rem : (19*e) % (2^64) < 2^64 := Int.emod_lt_of_pos _ (by decide)
  have bound : e < 2^24 := by omega
  have fit : 19*e < 2^64 := by omega
  have nonneg : 0 ≤ 19*e := by omega
  rw [Int.emod_eq_of_lt nonneg fit] at eq
  exact ⟨bound,fit,by unfold P; omega⟩

/-- Selecting the complementary half of the odd table gives the absolute digit
    in the negative half, including the final one-bit window. -/
theorem signedTable (half d : Int) (hd : 0 ≤ d ∧ d < 2*half) :
    (d < half → 2*d+1-2*half = -(2*(half-1-d)+1) ∧
        0 ≤ half-1-d ∧ half-1-d < half) ∧
    (half ≤ d → 2*d+1-2*half = 2*(d-half)+1 ∧
        0 ≤ d-half ∧ d-half < half) := by omega

def highRep (q : Int) : Int := if q < 19 then q+2*P else q+P

theorem highTableBounds (q : Int) (hq : 0 ≤ q ∧ q < P) :
    2^255 ≤ highRep q ∧ highRep q < 2^256 ∧
    (highRep q = q+P ∨ highRep q = q+2*P) := by
  unfold highRep
  split <;> unfold P at * <;> omega

/-- Both differences fit the four-limb chord operands. For the second,
    the circuit checks subtraction borrow, and the mathematical representative
    condition given here is sufficient for a canonical honest pair. -/
theorem chordDifferences (q x x' : Int) (hq : 2^255 ≤ q ∧ q < 2^256)
    (hx : 0 ≤ x ∧ x < 2^255) (hn : 0 ≤ x' ∧ x' < 2^255)
    (borrow : x ≤ x'+P) :
    0 < q-x ∧ q-x < 2^256 ∧ 0 ≤ x'+P-x ∧ x'+P-x < 2^256 := by
  unfold P at *
  omega

/-- Bounds for the nonnegative left terms in C1/C3, C2, E1 and E2.
    Product limbs are the four low and four high words of a four-by-four product.
    E2's separately added small-constant product may be a fifth-word value. -/
theorem verifierSumBounds (lo hi y n bias x scaled : Int)
    (hlo : lo < 2^256) (hhi : hi < 2^256)
    (hy : y < 2^256) (hn : n < 2^256) (hb : bias < 6*P)
    (hx : x < 2^255) (hs : scaled ≤ 486664*(2*P)) :
    lo + 38*hi + y + n < 2^262 ∧ lo + 38*hi + bias < 2^262 ∧
    lo + 38*hi + x + 486664 < 2^262 ∧ lo + 38*hi + scaled < 2^276 := by
  unfold P at *
  omega

/-- Endpoint y can be nonunique as a 255-bit word only in the 19-value tail.
    Imposing canonicality makes any linked field residue unique as an integer. -/
theorem canonicalUnique (x y k : Int) (hx : 0 ≤ x ∧ x < P) (hy : 0 ≤ y ∧ y < P)
    (modEq : x-y=P*k) : x=y := by
  have hp : 0 < P := by decide
  have bound : -P < P*k ∧ P*k < P := by omega
  have noPos : ¬ 1 ≤ k := by
    intro hk
    have low := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hp)
    rw [Int.mul_one] at low
    omega
  have noNeg : ¬ k ≤ -1 := by
    intro hk
    have high := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hp)
    rw [Int.mul_neg, Int.mul_one] at high
    omega
  have kz : k=0 := by omega
  rw [kz, Int.mul_zero] at modEq
  omega

end Zastava

/-! Capacity for the stacked RFC AIR. Each signing seed takes 145 rows and the
    hiding PCS opens each degree-d trace at two extension points plus Q queries.
    These lemmas take the backend's mask budget as a hypothesis about the protocol. -/
namespace Zastava.Custody

def Fits (n Q d height : Nat) : Prop :=
  145 * n ≤ height ∧ 2 * (Q + 2 * d) ≤ height

theorem capacity (n Q d height : Nat) :
    Fits n Q d height ↔ n ≤ height / 145 ∧ Q + 2*d ≤ height / 2 := by
  unfold Fits
  omega

/-- The arithmetic and hiding lower bounds both have to be checked before the
    next power of two can be selected. -/
theorem minimum (n Q d h : Nat) : Fits n Q d h ↔ max (145*n) (2*(Q+2*d)) ≤ h := by
  exact Nat.max_le.symm

theorem strong512 (n : Nat) : Fits n 144 8 512 ↔ n ≤ 3 := by
  rw [capacity]
  omega

theorem strong1024 (n : Nat) : Fits n 144 8 1024 ↔ n ≤ 7 := by
  rw [capacity]
  omega

theorem query112_to_113 : Fits 1 112 8 256 ∧ ¬Fits 1 113 8 256 ∧ Fits 1 113 8 512 := by
  unfold Fits
  omega

/-- The interval containing a row lower bound determines its smallest binary domain. -/
theorem powerCut (required k j : Nat) (lower : 2^k < required)
    (upper : required ≤ 2^(k+1)) : (required ≤ 2^j ↔ k+1 ≤ j) := by
  constructor
  · intro fit
    by_cases large : k+1 ≤ j
    · exact large
    · have low : j ≤ k := by omega
      have power := Nat.pow_le_pow_right (by decide : 0 < 2) low
      omega
  · intro large
    exact Nat.le_trans upper (Nat.pow_le_pow_right (by decide : 0 < 2) large)

theorem smallestStrong (j n : Nat) (atMostSeven : n ≤ 7) :
    Fits n 144 8 (2^j) ↔ (if n ≤ 3 then 9 else 10) ≤ j := by
  rw [minimum]
  by_cases small : n ≤ 3
  · rw [if_pos small]
    apply powerCut (max (145*n) 320) 8 j
    · change 256 < max (145*n) 320
      omega
    · change max (145*n) 320 ≤ 512
      omega
  · rw [if_neg small]
    apply powerCut (max (145*n) 320) 9 j
    · change 512 < max (145*n) 320
      omega
    · change max (145*n) 320 ≤ 1024
      omega

end Zastava.Custody

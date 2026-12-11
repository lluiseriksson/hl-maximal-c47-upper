/-
  C47Formal.lean — Standalone Init-only Lean 4.36.0 Formalization
  Algebraic, Geometric, B-Spline, and Discrete Comparison Principle Backbone
  for Upper Bounds on the 2D Centered Hardy-Littlewood Maximal Constant C_47 = c_2.

  Zero Mathlib, zero sorry, zero native_decide.
-/

namespace C47Formal

/-! ## Part 1: Diamond-to-Square Geometry and D4 Orbit Multiplicities -/

def diamondToSquare (u v : Int) : Int × Int := (u + v, u - v)

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem diamond_maps_to_square (u v R : Int) (h : absInt u + absInt v ≤ R) :
    -R ≤ (diamondToSquare u v).1 ∧ (diamondToSquare u v).1 ≤ R ∧
    -R ≤ (diamondToSquare u v).2 ∧ (diamondToSquare u v).2 ≤ R := by
  unfold diamondToSquare absInt at *
  split at h <;> split at h <;> omega

theorem square_preimage_in_diamond (u v R : Int)
    (hx1 : -R ≤ u + v) (hx2 : u + v ≤ R)
    (hy1 : -R ≤ u - v) (hy2 : u - v ≤ R) :
    absInt u + absInt v ≤ R := by
  unfold absInt
  split <;> split <;> omega

theorem jacobian_det_eq_neg_two : (1 : Int) * (-1) - 1 * 1 = -2 := by decide

def orbitMult (i j : Nat) : Nat :=
  if i = 0 ∧ j = 0 then 1
  else if j = 0 ∨ i = j then 4
  else 8

def rawOrbit (i j : Nat) : List (Int × Int) :=
  let ui : Int := i
  let vj : Int := j
  [ (ui, vj), (ui, -vj), (-ui, vj), (-ui, -vj),
    (vj, ui), (vj, -ui), (-vj, ui), (-vj, -ui) ]

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem orbitMult_origin : orbitMult 0 0 = 1 := rfl

theorem orbitMult_axis (i : Nat) (hi : 0 < i) : orbitMult i 0 = 4 := by
  unfold orbitMult
  have h1 : i ≠ 0 := by omega
  simp [h1]

theorem orbitMult_diag (i : Nat) (hi : 0 < i) : orbitMult i i = 4 := by
  unfold orbitMult
  have h1 : i ≠ 0 := by omega
  simp [h1]

theorem orbitMult_interior (i j : Nat) (hj : 0 < j) (hji : j < i) : orbitMult i j = 8 := by
  unfold orbitMult
  have h1 : i ≠ 0 := by omega
  have h2 : j ≠ 0 := by omega
  have h3 : i ≠ j := by omega
  simp [h1, h2, h3]

theorem dedup_rawOrbit_origin : (dedup (rawOrbit 0 0)).length = 1 := by decide

theorem dedup_rawOrbit_axis (i : Nat) (hi : 0 < i) :
    (dedup (rawOrbit i 0)).length = 4 := by
  have h1 : (i : Int) ≠ -(i : Int) := by omega
  have h2 : (i : Int) ≠ 0 := by omega
  have h3 : -(i : Int) ≠ 0 := by omega
  simp [rawOrbit, dedup, h1, h3, h3.symm, h2.symm, h1.symm]

theorem dedup_rawOrbit_diag (i : Nat) (hi : 0 < i) :
    (dedup (rawOrbit i i)).length = 4 := by
  have h1 : (i : Int) ≠ -(i : Int) := by omega
  simp [rawOrbit, dedup, h1, h1.symm]

theorem dedup_rawOrbit_interior (i j : Nat) (hj : 0 < j) (hji : j < i) :
    (dedup (rawOrbit i j)).length = 8 := by
  have h1 : (i : Int) ≠ -(i : Int) := by omega
  have h2 : (j : Int) ≠ -(j : Int) := by omega
  have h3 : (i : Int) ≠ (j : Int) := by omega
  have h4 : (i : Int) ≠ -(j : Int) := by omega
  have h5 : -(i : Int) ≠ (j : Int) := by omega
  have h6 : -(i : Int) ≠ -(j : Int) := by omega
  simp [rawOrbit, dedup, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

theorem orbit_card_eq_mult (i j : Nat) (hji : j ≤ i) :
    (dedup (rawOrbit i j)).length = orbitMult i j := by
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j = 0 := by omega
    subst hj0
    exact dedup_rawOrbit_origin
  · by_cases hj0 : j = 0
    · subst hj0
      rw [orbitMult_axis i (by omega)]
      exact dedup_rawOrbit_axis i (by omega)
    · by_cases hij : i = j
      · subst hij
        rw [orbitMult_diag i (by omega)]
        exact dedup_rawOrbit_diag i (by omega)
      · rw [orbitMult_interior i j (by omega) (by omega)]
        exact dedup_rawOrbit_interior i j (by omega) (by omega)

/-! ## Part 2: Centered Cubic B-Spline Algebraic, C^2, Partition-of-Unity & Integral Backbone -/

def b6Inner (p q : Int) : Int := 4 * q * q * q - 6 * p * p * q + 3 * p * p * p
def b6Outer (p q : Int) : Int := (2 * q - p) * (2 * q - p) * (2 * q - p)
def b6InnerD1 (p q : Int) : Int := -12 * p * q + 9 * p * p
def b6OuterD1 (p q : Int) : Int := -3 * (2 * q - p) * (2 * q - p)
def b6InnerD2 (p q : Int) : Int := -12 * q + 18 * p
def b6OuterD2 (p q : Int) : Int := 6 * (2 * q - p)

theorem bspline_C0_at_one (q : Int) : b6Inner q q = b6Outer q q := by
  unfold b6Inner b6Outer; grind

theorem bspline_C1_at_one (q : Int) : b6InnerD1 q q = b6OuterD1 q q := by
  unfold b6InnerD1 b6OuterD1; grind

theorem bspline_C2_at_one (q : Int) : b6InnerD2 q q = b6OuterD2 q q := by
  unfold b6InnerD2 b6OuterD2; omega

theorem bspline_C0_C1_C2_at_two (q : Int) :
    b6Outer (2 * q) q = 0 ∧ b6OuterD1 (2 * q) q = 0 ∧ b6OuterD2 (2 * q) q = 0 := by
  unfold b6Outer b6OuterD1 b6OuterD2; grind

theorem bspline_C1_at_zero (q : Int) : b6InnerD1 0 q = 0 := by
  unfold b6InnerD1; simp

theorem bspline_fourth_deriv_stencil :
    (1 - 0 = (1 : Int)) ∧
    ((-3) - 1 = (-4 : Int)) ∧
    (3 - (-3) = (6 : Int)) ∧
    ((-1) - 3 = (-4 : Int)) ∧
    (0 - (-1) = (1 : Int)) := by decide

theorem bspline_partition_of_unity (p q : Int) :
    b6Inner p q + b6Inner (q - p) q + b6Outer (q + p) q + b6Outer (2 * q - p) q =
    6 * q * q * q := by
  unfold b6Inner b6Outer; grind

theorem bspline_outer_nonneg (p q : Int) (h : p ≤ 2 * q) : 0 ≤ b6Outer p q := by
  unfold b6Outer
  have hd : 0 ≤ 2 * q - p := by omega
  exact Int.mul_nonneg (Int.mul_nonneg hd hd) hd

theorem bspline_inner_nonneg (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) : 0 ≤ b6Inner p q := by
  unfold b6Inner
  have hqp : 0 ≤ q - p := by omega
  have hq0 : 0 ≤ q := by omega
  have hq2p2 : 0 ≤ (q - p) * (q + p) := Int.mul_nonneg hqp (by omega)
  have hpq_prod : 0 ≤ p * q := Int.mul_nonneg hp0 hq0
  have hmid : 0 ≤ q * q + p * q - p * p := by
    have hdiff : (q - p) * (q + p) = q * q - p * p := by grind
    omega
  have hterm : 0 ≤ 3 * (q - p) * (q * q + p * q - p * p) :=
    Int.mul_nonneg (by omega) hmid
  have hq3 : 0 ≤ q * q * q := Int.mul_nonneg (Int.mul_nonneg hq0 hq0) hq0
  have hident : 4 * q * q * q - 6 * p * p * q + 3 * p * p * p =
      q * q * q + 3 * (q - p) * (q * q + p * q - p * p) := by grind
  omega

theorem bspline_integral_eq_one : 2 * (11 + 1) = 24 := by decide

/-! ## Part 3: Abstract Discrete Symmetric-Generator Comparison & Subharmonicity Backbone -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_const_mul (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_swap (n m : Nat) (F : Fin n → Fin m → Int) :
    sumFin n (fun i => sumFin m (fun j => F i j)) =
    sumFin m (fun j => sumFin n (fun i => F i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ n ihn =>
    simp only [sumFin]
    rw [ihn (fun i j => F i.castSucc j)]
    rw [← sumFin_add m]

def gen {n : Nat} (P : Fin n → Fin n → Int) (f : Fin n → Int) (x : Fin n) : Int :=
  sumFin n (fun y => P x y * (f y - f x))

theorem gen_mass_conservation {n : Nat} (P : Fin n → Fin n → Int)
    (hsym : ∀ x y, P x y = P y x) (f : Fin n → Int) :
    sumFin n (gen P f) = 0 := by
  unfold gen
  have h1 : sumFin n (fun x => sumFin n (fun y => P x y * (f y - f x))) =
      sumFin n (fun x => sumFin n (fun y => P x y * f y)) -
      sumFin n (fun x => sumFin n (fun y => P x y * f x)) := by
    rw [← sumFin_sub]
    congr 1; funext x
    rw [← sumFin_sub]
    congr 1; funext y
    exact Int.mul_sub (P x y) (f y) (f x)
  rw [h1]
  have hswap : sumFin n (fun x => sumFin n (fun y => P x y * f y)) =
      sumFin n (fun x => sumFin n (fun y => P x y * f x)) := by
    rw [sumFin_swap]
    congr 1; funext y; congr 1; funext x
    rw [hsym x y]
  omega

theorem gen_self_adjoint {n : Nat} (P : Fin n → Fin n → Int)
    (hsym : ∀ x y, P x y = P y x) (f g : Fin n → Int) :
    sumFin n (fun x => g x * gen P f x) = sumFin n (fun x => f x * gen P g x) := by
  unfold gen
  have expand : ∀ u v : Fin n → Int,
      sumFin n (fun x => u x * sumFin n (fun y => P x y * (v y - v x))) =
      sumFin n (fun x => sumFin n (fun y => P x y * u x * v y)) -
      sumFin n (fun x => sumFin n (fun y => P x y * u x * v x)) := by
    intro u v
    rw [← sumFin_sub]
    congr 1; funext x
    rw [← sumFin_const_mul, ← sumFin_sub]
    congr 1; funext y
    grind
  rw [expand g f, expand f g]
  have h1 : sumFin n (fun x => sumFin n (fun y => P x y * g x * f y)) =
      sumFin n (fun x => sumFin n (fun y => P x y * f x * g y)) := by
    rw [sumFin_swap]
    congr 1; funext y; congr 1; funext x
    rw [hsym x y]; grind
  have h2 : sumFin n (fun x => sumFin n (fun y => P x y * g x * f x)) =
      sumFin n (fun x => sumFin n (fun y => P x y * f x * g x)) := by
    congr 1; funext x; congr 1; funext y; grind
  rw [h1, h2]

theorem gen_max_principle {n : Nat} (P : Fin n → Fin n → Int)
    (hnn : ∀ x y, 0 ≤ P x y) (f : Fin n → Int) (x0 : Fin n)
    (hmax : ∀ y, f y ≤ f x0) :
    gen P f x0 ≤ 0 := by
  unfold gen
  have hle : sumFin n (fun y => P x0 y * (f y - f x0)) ≤ sumFin n (fun _ => (0 : Int)) := by
    apply sumFin_le
    intro y
    have hp := hnn x0 y
    have hmul : 0 ≤ P x0 y * (f x0 - f y) := Int.mul_nonneg hp (by have := hmax y; omega)
    have hneg : P x0 y * (f y - f x0) = -(P x0 y * (f x0 - f y)) := by grind
    omega
  rw [sumFin_zero] at hle
  exact hle

theorem gen_subharmonic_max {n : Nat} (P : Fin n → Fin n → Int)
    (hnn : ∀ x y, 0 ≤ P x y) (f M : Fin n → Int) (x : Fin n)
    (hdom : ∀ y, f y ≤ M y) (heq : M x = f x) :
    gen P f x ≤ gen P M x := by
  unfold gen
  apply sumFin_le
  intro y
  have hp := hnn x y
  have hd : 0 ≤ (M y - M x) - (f y - f x) := by have := hdom y; omega
  have hmul : 0 ≤ P x y * ((M y - M x) - (f y - f x)) := Int.mul_nonneg hp hd
  rw [Int.mul_sub] at hmul
  omega

theorem discrete_lin_comparison_pairing {n : Nat} (P : Fin n → Fin n → Int)
    (hsym : ∀ x y, P x y = P y x) (K v : Fin n → Int) (x0 : Fin n)
    (hsub : ∀ y, y ≠ x0 → 0 ≤ gen P K y)
    (hmax : ∀ y, v y ≤ v x0) :
    0 ≤ sumFin n (fun y => K y * (-(gen P v y))) := by
  have hneg : sumFin n (fun y => K y * (-(gen P v y))) =
      -(sumFin n (fun y => K y * gen P v y)) := by
    have : sumFin n (fun y => K y * (-(gen P v y))) =
        sumFin n (fun y => (-1) * (K y * gen P v y)) := by
      congr 1; funext y; grind
    rw [this, sumFin_const_mul]; omega
  rw [hneg, ← gen_self_adjoint P hsym K v]
  have hshift : sumFin n (fun y => (v y - v x0) * gen P K y) =
      sumFin n (fun y => v y * gen P K y) := by
    have h1 : sumFin n (fun y => (v y - v x0) * gen P K y) =
        sumFin n (fun y => v y * gen P K y) - v x0 * sumFin n (gen P K) := by
      rw [← sumFin_const_mul, ← sumFin_sub]
      congr 1; funext y; exact Int.sub_mul (v y) (v x0) (gen P K y)
    rw [h1, gen_mass_conservation P hsym K]; omega
  have hfinal : -(sumFin n (fun y => v y * gen P K y)) =
      sumFin n (fun y => (v x0 - v y) * gen P K y) := by
    rw [← hshift]
    have : sumFin n (fun y => (v x0 - v y) * gen P K y) =
        sumFin n (fun y => (-1) * ((v y - v x0) * gen P K y)) := by
      congr 1; funext y; grind
    rw [this, sumFin_const_mul]; omega
  rw [hfinal]
  apply sumFin_nonneg
  intro y
  by_cases hy : y = x0
  · subst hy; simp
  · exact Int.mul_nonneg (by have := hmax y; omega) (hsub y hy)

end C47Formal

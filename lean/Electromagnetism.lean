import Init

/-!
# lean-electromagnetism, pilot floor

This file is Tier 1. It proves real theorems in an abstract
finite-dimensional model. It does not touch the bottleneck.
The bottleneck is the Maxwell PDE system on R3: existence,
uniqueness, and regularity of solutions, and the vector
calculus it needs on R3. That work stays open.

Convention, locked here: the cross product follows the
right-hand rule, `cross a b = - cross b a`, and the signs
are the usual ones, `curl E = - dt B` and
`curl B = mu0 * J + mu0 * eps0 * dt E`. Vectors are
functions `Fin 3 -> R`, the dot product sums the three
components, and time derivatives commute with div and curl.

This file does not prove the Maxwell PDE system on R3.
It does not prove Kerr stability. It does not prove the
Yang-Mills mass gap. It does not prove Navier-Stokes.
It uses standalone Lean core only, no Mathlib import.
Mathlib integration is queued in GAP.md.

Downstream failing example, from Stage 1: a researcher wants
`#check @MaxwellEquations` in Mathlib. Lean has no such
identifier in Mathlib today. This file does not add it to
Mathlib. It builds the abstract layer that a Mathlib layer
would need to state it.
-/

namespace LeanEM

universe u

/-- Abstract scalars: a field with negation, subtraction, inverses, and an order. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  inv : R → R
  le : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  mul_neg : ∀ a b, neg (mul a b) = mul a (neg b)
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  one_nonneg : le zero one
  le_add_nonneg : ∀ a b, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  inv_nonneg : ∀ a, le zero a → le zero (inv a)

/-- Abstract vector operations over the scalars. -/
structure Vops (R V : Type u) (s : Scalars R) where
  zero : V
  add : V → V → V
  neg : V → V
  sub : V → V → V
  scale : R → V → V
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  add_neg_cancel : ∀ x, add x (neg x) = zero
  neg_zero : neg zero = zero
  sub_eq_add_neg : ∀ x y, sub x y = add x (neg y)
  scale_add : ∀ a x y, scale a (add x y) = add (scale a x) (scale a y)
  scale_mul : ∀ a b x, scale (s.mul a b) x = scale a (scale b x)
  scale_one : ∀ x, scale s.one x = x
  scale_zero : ∀ a, scale a zero = zero

/-- 3-vectors: functions from the three coordinate indices to scalars. -/
abbrev V3 (R : Type u) : Type u := Fin 3 → R

/-- The dot product: the sum of the three component products. -/
def dot {R : Type u} (s : Scalars R) (a b : V3 R) : R :=
  s.add (s.add (s.mul (a 0) (b 0)) (s.mul (a 1) (b 1))) (s.mul (a 2) (b 2))

/-- The cross product, by the explicit right-hand-rule formula. -/
def cross {R : Type u} (s : Scalars R) (a b : V3 R) : V3 R :=
  fun i =>
    if i = 0 then s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1))
    else if i = 1 then s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2))
    else s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0))

section ScalarLemmas

variable {R : Type u} {s : Scalars R}

/-- A cyclic permutation of a triple product. -/
theorem mul_perm (a b c : R) :
    s.mul (s.mul a b) c = s.mul (s.mul b c) a := by
  calc s.mul (s.mul a b) c = s.mul a (s.mul b c) := s.mul_assoc a b c
    _ = s.mul (s.mul b c) a := s.mul_comm a (s.mul b c)

/-- Swapping the last two factors of a triple product. -/
theorem mul_swap_last (a b c : R) :
    s.mul (s.mul a b) c = s.mul (s.mul a c) b := by
  calc s.mul (s.mul a b) c = s.mul a (s.mul b c) := s.mul_assoc a b c
    _ = s.mul a (s.mul c b) := by rw [s.mul_comm b c]
    _ = s.mul (s.mul a c) b := (s.mul_assoc a c b).symm

/-- Negation swaps the sides of a subtraction. -/
theorem neg_sub (a b : R) : s.neg (s.sub a b) = s.sub b a := by
  calc s.neg (s.sub a b) = s.neg (s.add a (s.neg b)) := by rw [s.sub_eq_add_neg]
    _ = s.add (s.neg a) (s.neg (s.neg b)) := s.neg_add a (s.neg b)
    _ = s.add (s.neg a) b := by rw [s.neg_neg]
    _ = s.add b (s.neg a) := s.add_comm _ _
    _ = s.sub b a := (s.sub_eq_add_neg b a).symm

/-- A telescoping sum of two differences. -/
theorem sub_add_neg (a b c : R) :
    s.add (s.add a (s.neg b)) (s.add b (s.neg c)) = s.add a (s.neg c) := by
  calc s.add (s.add a (s.neg b)) (s.add b (s.neg c))
      = s.add (s.add (s.add a (s.neg b)) b) (s.neg c) := (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add (s.neg b) b)) (s.neg c) := by
        rw [s.add_assoc a (s.neg b) b]
    _ = s.add (s.add a s.zero) (s.neg c) := by rw [s.neg_add_cancel]
    _ = s.add a (s.neg c) := by rw [s.add_zero]

/-- Three differences that cancel cyclically, in one direction. -/
theorem neg_telescope (x y z : R) :
    s.add (s.add (s.add x (s.neg z)) (s.add y (s.neg x)))
      (s.add z (s.neg y)) = s.zero := by
  rw [s.add_comm (s.add x (s.neg z)) (s.add y (s.neg x)),
    sub_add_neg y x z, sub_add_neg y z y, s.add_neg_cancel]

/-- Three differences that cancel cyclically, in the other direction. -/
theorem neg_telescope_rev (x y z : R) :
    s.add (s.add (s.add x (s.neg y)) (s.add y (s.neg z)))
      (s.add z (s.neg x)) = s.zero := by
  rw [sub_add_neg x y z, sub_add_neg x z x, s.add_neg_cancel]

end ScalarLemmas

section Vec3Ops

variable {R : Type u} (s : Scalars R)

/-- The pointwise vector operations on 3-vectors. -/
def vec3Vops : Vops R (V3 R) s where
  zero := fun _ => s.zero
  add := fun x y i => s.add (x i) (y i)
  neg := fun x i => s.neg (x i)
  sub := fun x y i => s.sub (x i) (y i)
  scale := fun a x i => s.mul a (x i)
  add_comm := fun _x _y => funext fun _i => s.add_comm _ _
  add_assoc := fun _x _y _z => funext fun _i => s.add_assoc _ _ _
  zero_add := fun _x => funext fun _i => s.zero_add _
  add_zero := fun _x => funext fun _i => s.add_zero _
  neg_add_cancel := fun _x => funext fun _i => s.neg_add_cancel _
  add_neg_cancel := fun _x => funext fun _i => s.add_neg_cancel _
  neg_zero := funext fun _i => s.neg_zero
  sub_eq_add_neg := fun _x _y => funext fun _i => s.sub_eq_add_neg _ _
  scale_add := fun _a _x _y => funext fun _i => s.mul_add _a _ _
  scale_mul := fun _a _b _x => funext fun _i => s.mul_assoc _a _b _
  scale_one := fun _x => funext fun _i => s.one_mul _
  scale_zero := fun a => funext fun _i => s.mul_zero a

end Vec3Ops

section CrossLemmas

variable {R : Type u} {s : Scalars R}

/-- The 0-component of a cross product. -/
theorem cross_zero (a b : V3 R) :
    cross s a b 0 = s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1)) := by
  show (if (0 : Fin 3) = 0
      then s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1))
      else if (0 : Fin 3) = 1
        then s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2))
        else s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)))
    = s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1))
  rw [if_pos (show (0 : Fin 3) = 0 from rfl)]

/-- The 1-component of a cross product. -/
theorem cross_one (a b : V3 R) :
    cross s a b 1 = s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2)) := by
  show (if (1 : Fin 3) = 0
      then s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1))
      else if (1 : Fin 3) = 1
        then s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2))
        else s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)))
    = s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2))
  rw [if_neg (show (1 : Fin 3) ≠ 0 from by decide),
    if_pos (show (1 : Fin 3) = 1 from rfl)]

/-- The 2-component of a cross product. -/
theorem cross_two (a b : V3 R) :
    cross s a b 2 = s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)) := by
  show (if (2 : Fin 3) = 0
      then s.sub (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1))
      else if (2 : Fin 3) = 1
        then s.sub (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2))
        else s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)))
    = s.sub (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0))
  rw [if_neg (show (2 : Fin 3) ≠ 0 from by decide),
    if_neg (show (2 : Fin 3) ≠ 1 from by decide)]

/-- The cross product is orthogonal to its first factor. -/
theorem dot_cross_self_left (a b : V3 R) :
    dot s (cross s a b) a = s.zero := by
  have e1 : s.mul (s.mul (a 1) (b 2)) (a 0)
      = s.mul (s.mul (a 0) (b 2)) (a 1) := by
    calc s.mul (s.mul (a 1) (b 2)) (a 0)
        = s.mul (s.mul (b 2) (a 0)) (a 1) := mul_perm (a 1) (b 2) (a 0)
      _ = s.mul (s.mul (a 0) (b 2)) (a 1) := by rw [s.mul_comm (b 2) (a 0)]
  have e2 : s.mul (s.mul (a 2) (b 0)) (a 1)
      = s.mul (s.mul (a 1) (b 0)) (a 2) := by
    calc s.mul (s.mul (a 2) (b 0)) (a 1)
        = s.mul (s.mul (b 0) (a 1)) (a 2) := mul_perm (a 2) (b 0) (a 1)
      _ = s.mul (s.mul (a 1) (b 0)) (a 2) := by rw [s.mul_comm (b 0) (a 1)]
  have e3 : s.mul (s.mul (a 0) (b 1)) (a 2)
      = s.mul (s.mul (a 2) (b 1)) (a 0) := by
    calc s.mul (s.mul (a 0) (b 1)) (a 2)
        = s.mul (s.mul (b 1) (a 2)) (a 0) := mul_perm (a 0) (b 1) (a 2)
      _ = s.mul (s.mul (a 2) (b 1)) (a 0) := by rw [s.mul_comm (b 1) (a 2)]
  show s.add (s.add (s.mul (cross s a b 0) (a 0)) (s.mul (cross s a b 1) (a 1)))
      (s.mul (cross s a b 2) (a 2)) = s.zero
  rw [cross_zero, cross_one, cross_two,
    s.sub_mul (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1)) (a 0),
    s.sub_mul (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2)) (a 1),
    s.sub_mul (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)) (a 2),
    s.sub_eq_add_neg, s.sub_eq_add_neg, s.sub_eq_add_neg,
    ← e3, ← e1, ← e2]
  exact neg_telescope _ _ _

/-- The cross product is orthogonal to its second factor. -/
theorem dot_cross_self_right (a b : V3 R) :
    dot s (cross s a b) b = s.zero := by
  have f1 : s.mul (s.mul (a 1) (b 2)) (b 0)
      = s.mul (s.mul (a 1) (b 0)) (b 2) :=
    mul_swap_last (a 1) (b 2) (b 0)
  have f2 : s.mul (s.mul (a 2) (b 0)) (b 1)
      = s.mul (s.mul (a 2) (b 1)) (b 0) :=
    mul_swap_last (a 2) (b 0) (b 1)
  have f3 : s.mul (s.mul (a 0) (b 1)) (b 2)
      = s.mul (s.mul (a 0) (b 2)) (b 1) :=
    mul_swap_last (a 0) (b 1) (b 2)
  show s.add (s.add (s.mul (cross s a b 0) (b 0)) (s.mul (cross s a b 1) (b 1)))
      (s.mul (cross s a b 2) (b 2)) = s.zero
  rw [cross_zero, cross_one, cross_two,
    s.sub_mul (s.mul (a 1) (b 2)) (s.mul (a 2) (b 1)) (b 0),
    s.sub_mul (s.mul (a 2) (b 0)) (s.mul (a 0) (b 2)) (b 1),
    s.sub_mul (s.mul (a 0) (b 1)) (s.mul (a 1) (b 0)) (b 2),
    s.sub_eq_add_neg, s.sub_eq_add_neg, s.sub_eq_add_neg,
    ← f2, ← f3, ← f1]
  exact neg_telescope_rev _ _ _

/-- Swapping the factors negates the cross product, component by component. -/
theorem cross_antisymm_apply (a b : V3 R) (i : Fin 3) :
    cross s a b i = s.neg (cross s b a i) := by
  by_cases h0 : i = 0
  · subst h0
    rw [cross_zero, cross_zero, neg_sub, s.mul_comm (b 2) (a 1),
      s.mul_comm (b 1) (a 2)]
  · by_cases h1 : i = 1
    · subst h1
      rw [cross_one, cross_one, neg_sub, s.mul_comm (b 0) (a 2),
        s.mul_comm (b 2) (a 0)]
    · have h2 : i = 2 := by
        have hv0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hv1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        have hlt : i.val < 3 := i.isLt
        have hv2 : i.val = 2 := by omega
        exact Fin.ext hv2
      subst h2
      rw [cross_two, cross_two, neg_sub, s.mul_comm (b 1) (a 0),
        s.mul_comm (b 0) (a 1)]

/-- Swapping the factors negates the cross product. -/
theorem cross_antisymm (a b : V3 R) :
    cross s a b = (vec3Vops s).neg (cross s b a) := by
  funext i
  show cross s a b i = s.neg (cross s b a i)
  exact cross_antisymm_apply a b i

end CrossLemmas

/-- Positivity of the dot product, as an assumed inner-product layer. -/
structure VecInner {R : Type u} (s : Scalars R) where
  dot_nonneg : ∀ a : V3 R, s.le s.zero (dot s a a)
  dot_eq_zero : ∀ a : V3 R, dot s a a = s.zero → a = (vec3Vops s).zero

/-- Abstract differential operators: grad, div, curl, and time derivatives. -/
structure DiffOps {R : Type u} (s : Scalars R) (v : Vops R (V3 R) s) where
  grad : R → V3 R
  div : V3 R → R
  curl : V3 R → V3 R
  dtS : R → R
  dtV : V3 R → V3 R
  div_curl : ∀ x, div (curl x) = s.zero
  curl_grad : ∀ f, curl (grad f) = v.zero
  div_add : ∀ x y, div (v.add x y) = s.add (div x) (div y)
  div_scale : ∀ a x, div (v.scale a x) = s.mul a (div x)
  div_neg : ∀ x, div (v.neg x) = s.neg (div x)
  curl_add : ∀ x y, curl (v.add x y) = v.add (curl x) (curl y)
  curl_scale : ∀ a x, curl (v.scale a x) = v.scale a (curl x)
  curl_neg : ∀ x, curl (v.neg x) = v.neg (curl x)
  grad_add : ∀ x y, grad (s.add x y) = v.add (grad x) (grad y)
  grad_scale : ∀ a x, grad (s.mul a x) = v.scale a (grad x)
  grad_neg : ∀ x, grad (s.neg x) = v.neg (grad x)
  dtS_add : ∀ x y, dtS (s.add x y) = s.add (dtS x) (dtS y)
  dtS_scale : ∀ a x, dtS (s.mul a x) = s.mul a (dtS x)
  dtS_neg : ∀ x, dtS (s.neg x) = s.neg (dtS x)
  dtV_add : ∀ x y, dtV (v.add x y) = v.add (dtV x) (dtV y)
  dtV_scale : ∀ a x, dtV (v.scale a x) = v.scale a (dtV x)
  dtV_neg : ∀ x, dtV (v.neg x) = v.neg (dtV x)
  div_dt : ∀ x, div (dtV x) = dtS (div x)
  curl_dt : ∀ x, curl (dtV x) = dtV (curl x)

/-- The four Maxwell equations, with the wave speed fixed by the constants. -/
structure MaxwellSystem {R : Type u} {s : Scalars R} {v : Vops R (V3 R) s}
    (d : DiffOps s v) where
  E : V3 R
  B : V3 R
  J : V3 R
  rho : R
  eps0 : R
  mu0 : R
  c : R
  c_sq : s.mul c c = s.inv (s.mul mu0 eps0)
  gaussE : s.mul eps0 (d.div E) = rho
  gaussB : d.div B = s.zero
  faraday : d.curl E = v.neg (d.dtV B)
  ampere : d.curl B = v.add (v.scale mu0 J)
    (v.scale (s.mul mu0 eps0) (d.dtV E))

section Theorems

variable {R : Type u} {s : Scalars R} {v : Vops R (V3 R) s} {d : DiffOps s v}

/-- The electromagnetic energy density, with the usual half factors. -/
def energyDensity (m : MaxwellSystem d) : R :=
  s.add (s.mul (s.mul m.eps0 (s.inv (s.add s.one s.one))) (dot s m.E m.E))
    (s.mul (s.mul (s.inv m.mu0) (s.inv (s.add s.one s.one))) (dot s m.B m.B))

/-- Charge continuity: the charge density changes only by current flow. -/
theorem charge_continuity (m : MaxwellSystem d) (hmu0 : m.mu0 ≠ s.zero) :
    s.add (d.dtS m.rho) (d.div m.J) = s.zero := by
  have hdt : d.dtS m.rho = s.mul m.eps0 (d.div (d.dtV m.E)) := by
    have h := congrArg d.dtS m.gaussE
    rw [d.dtS_scale, ← d.div_dt] at h
    exact h.symm
  have hamp : s.add (s.mul m.mu0 (d.div m.J))
      (s.mul (s.mul m.mu0 m.eps0) (d.div (d.dtV m.E))) = s.zero := by
    have h := d.div_curl m.B
    rw [m.ampere, d.div_add, d.div_scale, d.div_scale] at h
    exact h
  have hmul : s.mul m.mu0 (s.add (d.dtS m.rho) (d.div m.J)) = s.zero := by
    rw [s.mul_add, hdt, ← s.mul_assoc, s.add_comm]
    exact hamp
  cases s.mul_eq_zero _ _ hmul with
  | inl h => exact absurd h hmu0
  | inr h => exact h

/-- A magnetic field written as a curl has no divergence. -/
theorem potentials_gaussB (A B : V3 R) (hB : B = d.curl A) :
    d.div B = s.zero := by
  rw [hB]
  exact d.div_curl A

/-- Potentials give Faraday's law: the curl of E plus dt B is zero. -/
theorem potentials_faraday (phi : R) (A : V3 R) (E B : V3 R)
    (hE : E = v.add (v.neg (d.grad phi)) (v.neg (d.dtV A)))
    (hB : B = d.curl A) :
    v.add (d.curl E) (d.dtV B) = v.zero := by
  rw [hE, hB, d.curl_add, d.curl_neg, d.curl_neg, d.curl_grad, d.curl_dt,
    v.neg_zero, v.zero_add]
  exact v.neg_add_cancel _

/-- A gauge shift of the vector potential leaves B unchanged. -/
theorem gauge_invariance_B (A : V3 R) (f : R) :
    d.curl (v.sub A (d.grad f)) = d.curl A := by
  rw [v.sub_eq_add_neg, d.curl_add, d.curl_neg, d.curl_grad, v.neg_zero,
    v.add_zero]

/-- The wave-speed relation: c squared times mu0 times eps0 is one. -/
theorem wave_speed (m : MaxwellSystem d)
    (h : s.mul m.mu0 m.eps0 ≠ s.zero) :
    s.mul (s.mul m.c m.c) (s.mul m.mu0 m.eps0) = s.one := by
  rw [m.c_sq, s.inv_mul_cancel _ h]

/-- The energy density is never negative, for non-negative constants. -/
theorem energy_nonneg (vi : VecInner s) (m : MaxwellSystem d)
    (he : s.le s.zero m.eps0) (hm : s.le s.zero m.mu0) :
    s.le s.zero (energyDensity m) := by
  have htwo : s.le s.zero (s.add s.one s.one) :=
    s.le_add_nonneg _ _ s.one_nonneg s.one_nonneg
  have hinv2 : s.le s.zero (s.inv (s.add s.one s.one)) := s.inv_nonneg _ htwo
  have hE : s.le s.zero
      (s.mul (s.mul m.eps0 (s.inv (s.add s.one s.one))) (dot s m.E m.E)) :=
    s.mul_nonneg _ _ (s.mul_nonneg _ _ he hinv2) (vi.dot_nonneg m.E)
  have hB : s.le s.zero
      (s.mul (s.mul (s.inv m.mu0) (s.inv (s.add s.one s.one)))
        (dot s m.B m.B)) :=
    s.mul_nonneg _ _ (s.mul_nonneg _ _ (s.inv_nonneg _ hm) hinv2)
      (vi.dot_nonneg m.B)
  exact s.le_add_nonneg _ _ hE hB

end Theorems

/-- Compiled example: the cross product is orthogonal to its first factor. -/
example {R : Type u} {s : Scalars R} (a b : V3 R) :
    dot s (cross s a b) a = s.zero :=
  dot_cross_self_left a b

/-- Compiled example: the divergence of a curl is zero. -/
example {R : Type u} {s : Scalars R} {v : Vops R (V3 R) s}
    {d : DiffOps s v} (A : V3 R) : d.div (d.curl A) = s.zero :=
  d.div_curl A

#print axioms dot_cross_self_left
#print axioms dot_cross_self_right
#print axioms cross_antisymm
#print axioms charge_continuity
#print axioms potentials_gaussB
#print axioms potentials_faraday
#print axioms gauge_invariance_B
#print axioms wave_speed
#print axioms energy_nonneg

end LeanEM

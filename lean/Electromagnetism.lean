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

section PlaneWaveSpeed

variable {R : Type u} {s : Scalars R} {v : Vops R (V3 R) s} {d : DiffOps s v}

/-!
### Plane wave speed, Tier 2 unit T-EM

Named results: a plane wave in vacuum Maxwell theory travels at
the speed `c` fixed by `c^2 = 1 / (mu0 * eps0)`: the dispersion
relation `omega^2 = c^2 * k^2` and the phase speed `omega / k = c`
(in squared form). Griffiths, Introduction to Electrodynamics,
Chapter 9, and Jackson, Classical Electrodynamics, Chapter 7.

The pilot proves the wave-speed relation `wave_speed` for the
constants alone. This section proves the plane-wave step.

Setting, stated plainly. The wave travels in the `+x` direction:
the wave vector is `waveVectorX s k = (k, 0, 0)`. The fields `E`
and `B` are the fields of a vacuum Maxwell system `m` (the mode
equations below are the vacuum content used here; `J` and `rho`
do not enter the mode algebra). For a harmonic mode, Faraday's
law `curl E = - dt B` and Ampere's law
`curl B = mu0 * eps0 * dt E` reduce, with the pilot's sign
conventions and the phase convention of Griffiths Chapter 9, to
the two mode equations used as hypotheses in every theorem here:

- `hF : cross p E = omega • B`, where `p = waveVectorX s k`,
- `hA : cross p B = - (mu0 * eps0 * omega) • E`.

These are hypotheses, not proved facts: no harmonic field, no
trigonometric or exponential mode, and no spatial derivative
operator on `R^3` is constructed in this file. That is gap G1
and G3 of GAP-v01.md, and it stays open. What this section
proves is everything that follows from the mode equations by
the pilot's own algebra: transversality of both fields is
derived (not assumed), the dispersion scalar identity
`k^2 = mu0 * eps0 * omega^2` is derived by composing the two
mode equations and cancelling a nonzero field component, and
the wave-speed and phase-speed facts then follow from the
pilot's `wave_speed`.
-/

/-- Subtraction of zero, on the right. -/
theorem pw_sub_zero (a : R) : s.sub a s.zero = a := by
  rw [s.sub_eq_add_neg, s.neg_zero, s.add_zero]

/-- Subtraction of a value from zero is its negation. -/
theorem pw_zero_sub (a : R) : s.sub s.zero a = s.neg a := by
  rw [s.sub_eq_add_neg, s.zero_add]

/-- A value minus itself is zero. -/
theorem pw_sub_self (a : R) : s.sub a a = s.zero := by
  rw [s.sub_eq_add_neg, s.add_neg_cancel]

/-- A negated value is zero only when the value is zero. -/
theorem pw_eq_zero_of_neg_eq_zero {a : R} (h : s.neg a = s.zero) : a = s.zero := by
  calc a = s.neg (s.neg a) := (s.neg_neg a).symm
    _ = s.neg s.zero := by rw [h]
    _ = s.zero := s.neg_zero

/-- Right cancellation of a nonzero scalar factor. -/
theorem pw_mul_cancel_right {a b c : R} (h : s.mul a c = s.mul b c)
    (hc : c ≠ s.zero) : a = b := by
  have h0 : s.sub (s.mul a c) (s.mul b c) = s.zero := by
    rw [h, pw_sub_self]
  have h1 : s.mul (s.sub a b) c = s.zero := by
    rw [s.sub_mul]
    exact h0
  have h2 : s.sub a b = s.zero := by
    cases s.mul_eq_zero _ _ h1 with
    | inl h => exact h
    | inr h => exact absurd h hc
  have h3 : s.add a (s.neg b) = s.zero := by
    rw [← s.sub_eq_add_neg]
    exact h2
  calc a = s.add a s.zero := (s.add_zero a).symm
    _ = s.add a (s.add (s.neg b) b) := by rw [s.neg_add_cancel]
    _ = s.add (s.add a (s.neg b)) b := (s.add_assoc a (s.neg b) b).symm
    _ = s.add s.zero b := by rw [h3]
    _ = b := s.zero_add b

/-- The four-factor middle swap: `(a*b)*(c*d) = (a*c)*(b*d)`. -/
theorem pw_mul_mul_mul (a b c d : R) :
    s.mul (s.mul a b) (s.mul c d) = s.mul (s.mul a c) (s.mul b d) := by
  calc s.mul (s.mul a b) (s.mul c d) = s.mul a (s.mul b (s.mul c d)) :=
        s.mul_assoc a b (s.mul c d)
    _ = s.mul a (s.mul (s.mul b c) d) := by rw [← s.mul_assoc b c d]
    _ = s.mul a (s.mul (s.mul c b) d) := by rw [s.mul_comm b c]
    _ = s.mul a (s.mul c (s.mul b d)) := by rw [s.mul_assoc c b d]
    _ = s.mul (s.mul a c) (s.mul b d) := (s.mul_assoc a c (s.mul b d)).symm

/-- The wave vector for travel in the `+x` direction: `(k, 0, 0)`. -/
def waveVectorX (t : Scalars R) (k : R) : V3 R :=
  fun i => if i = 0 then k else t.zero

/-- The 0-component of the wave vector is `k`. -/
theorem waveVectorX_zero (k : R) : waveVectorX s k 0 = k :=
  if_pos rfl

/-- The 1-component of the wave vector is zero. -/
theorem waveVectorX_one (k : R) : waveVectorX s k 1 = s.zero :=
  if_neg (by decide)

/-- The 2-component of the wave vector is zero. -/
theorem waveVectorX_two (k : R) : waveVectorX s k 2 = s.zero :=
  if_neg (by decide)

/-- The 0-component of `p × E` is zero: the first transversality input. -/
theorem cross_waveVectorX_zero (k : R) (E : V3 R) :
    cross s (waveVectorX s k) E 0 = s.zero := by
  rw [cross_zero, waveVectorX_one, waveVectorX_two, s.zero_mul, s.zero_mul,
    pw_sub_self]

/-- The 1-component of `p × E` is `-(k * E 2)`. -/
theorem cross_waveVectorX_one (k : R) (E : V3 R) :
    cross s (waveVectorX s k) E 1 = s.neg (s.mul k (E 2)) := by
  rw [cross_one, waveVectorX_two, waveVectorX_zero, s.zero_mul, pw_zero_sub]

/-- The 2-component of `p × E` is `k * E 1`. -/
theorem cross_waveVectorX_two (k : R) (E : V3 R) :
    cross s (waveVectorX s k) E 2 = s.mul k (E 1) := by
  rw [cross_two, waveVectorX_zero, waveVectorX_one, s.zero_mul, pw_sub_zero]

/-- The dot product of the wave vector with a field is `k` times
    the field's 0-component. -/
theorem dot_waveVectorX (k : R) (E : V3 R) :
    dot s (waveVectorX s k) E = s.mul k (E 0) := by
  show s.add (s.add (s.mul (waveVectorX s k 0) (E 0))
      (s.mul (waveVectorX s k 1) (E 1))) (s.mul (waveVectorX s k 2) (E 2))
    = s.mul k (E 0)
  rw [waveVectorX_zero, waveVectorX_one, waveVectorX_two, s.zero_mul,
    s.zero_mul, s.add_zero, s.add_zero]

/-- Faraday mode equation, 2-component: `omega * B 2 = k * E 1`. -/
theorem pw_faraday_two (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B) :
    s.mul ω (m.B 2) = s.mul k (m.E 1) := by
  have h := congrFun hF 2
  rw [cross_waveVectorX_two] at h
  exact h.symm

/-- Faraday mode equation, 1-component:
    `omega * B 1 = -(k * E 2)`. -/
theorem pw_faraday_one (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B) :
    s.mul ω (m.B 1) = s.neg (s.mul k (m.E 2)) := by
  have h := congrFun hF 1
  rw [cross_waveVectorX_one] at h
  exact h.symm

/-- Transversality of `B`, derived from the Faraday mode
    equation: `B 0 = 0` when `omega ≠ 0`. -/
theorem pw_B_zero (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hω : ω ≠ s.zero) : m.B 0 = s.zero := by
  have h := congrFun hF 0
  rw [cross_waveVectorX_zero] at h
  have h2 : s.mul ω (m.B 0) = s.zero := h.symm
  cases s.mul_eq_zero _ _ h2 with
  | inl h => exact absurd h hω
  | inr h => exact h

/-- Transversality of `E`, derived from the Ampere mode
    equation: `E 0 = 0` when `mu0 * eps0 * omega ≠ 0`. -/
theorem pw_E_zero (m : MaxwellSystem d) (k ω : R)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E)
    (hX : s.mul (s.mul m.mu0 m.eps0) ω ≠ s.zero) : m.E 0 = s.zero := by
  have h := congrFun hA 0
  rw [cross_waveVectorX_zero] at h
  have h2 : s.mul (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) (m.E 0) = s.zero :=
    h.symm
  rw [← s.neg_mul] at h2
  have h3 : s.mul (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 0) = s.zero :=
    pw_eq_zero_of_neg_eq_zero h2
  cases s.mul_eq_zero _ _ h3 with
  | inl h => exact absurd h hX
  | inr h => exact h

/-- The wave vector is perpendicular to `E`: `p • E = 0`. -/
theorem pw_dot_waveVectorX_E (m : MaxwellSystem d) (k ω : R)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E)
    (hX : s.mul (s.mul m.mu0 m.eps0) ω ≠ s.zero) :
    dot s (waveVectorX s k) m.E = s.zero := by
  rw [dot_waveVectorX, pw_E_zero m k ω hA hX, s.mul_zero]

/-- The wave vector is perpendicular to `B`: `p • B = 0`. -/
theorem pw_dot_waveVectorX_B (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hω : ω ≠ s.zero) :
    dot s (waveVectorX s k) m.B = s.zero := by
  rw [dot_waveVectorX, pw_B_zero m k ω hF hω, s.mul_zero]

/-- Ampere mode equation, 1-component, with the negation
    cancelled: `k * B 2 = (mu0 * eps0 * omega) * E 1`. -/
theorem pw_ampere_one (m : MaxwellSystem d) (k ω : R)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E) :
    s.mul k (m.B 2) = s.mul (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 1) := by
  have h := congrFun hA 1
  rw [cross_waveVectorX_one] at h
  have h2 : s.neg (s.mul k (m.B 2))
      = s.neg (s.mul (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 1)) := by
    calc s.neg (s.mul k (m.B 2)) = s.mul (s.neg (s.mul (s.mul m.mu0 m.eps0) ω))
          (m.E 1) := h
      _ = s.neg (s.mul (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 1)) := by
          rw [← s.neg_mul]
  have h3 := congrArg s.neg h2
  rwa [s.neg_neg, s.neg_neg] at h3

/-- The composed mode equations, before cancellation:
    `k^2 * E 1 = (mu0 * eps0 * omega^2) * E 1`. -/
theorem pw_dispersion_mul (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E) :
    s.mul (s.mul k k) (m.E 1)
      = s.mul (s.mul (s.mul m.mu0 m.eps0) (s.mul ω ω)) (m.E 1) := by
  have hB2 := pw_faraday_two m k ω hF
  have hA1 := pw_ampere_one m k ω hA
  calc s.mul (s.mul k k) (m.E 1) = s.mul k (s.mul k (m.E 1)) :=
        s.mul_assoc k k (m.E 1)
    _ = s.mul k (s.mul ω (m.B 2)) := by rw [hB2]
    _ = s.mul (s.mul k ω) (m.B 2) := (s.mul_assoc k ω (m.B 2)).symm
    _ = s.mul (s.mul ω k) (m.B 2) := by rw [s.mul_comm k ω]
    _ = s.mul ω (s.mul k (m.B 2)) := s.mul_assoc ω k (m.B 2)
    _ = s.mul ω (s.mul (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 1)) := by rw [hA1]
    _ = s.mul (s.mul ω (s.mul (s.mul m.mu0 m.eps0) ω)) (m.E 1) :=
        (s.mul_assoc ω (s.mul (s.mul m.mu0 m.eps0) ω) (m.E 1)).symm
    _ = s.mul (s.mul (s.mul (s.mul m.mu0 m.eps0) ω) ω) (m.E 1) := by
        rw [s.mul_comm ω (s.mul (s.mul m.mu0 m.eps0) ω)]
    _ = s.mul (s.mul (s.mul m.mu0 m.eps0) (s.mul ω ω)) (m.E 1) := by
        rw [s.mul_assoc (s.mul m.mu0 m.eps0) ω ω]

/-- The dispersion scalar identity, derived from the two mode
    equations by cancelling the nonzero component `E 1`:
    `k^2 = mu0 * eps0 * omega^2`. -/
theorem pw_dispersion (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E)
    (hE1 : m.E 1 ≠ s.zero) :
    s.mul k k = s.mul (s.mul m.mu0 m.eps0) (s.mul ω ω) :=
  pw_mul_cancel_right (pw_dispersion_mul m k ω hF hA) hE1

/-- The plane-wave wave-speed fact: a vacuum plane wave in the
    pilot's Maxwell system satisfies `omega^2 = c^2 * k^2`, with
    `c` the pilot's wave speed. This is the dispersion relation
    of Griffiths Chapter 9 in squared form. -/
theorem pw_wave_speed_sq (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E)
    (hE1 : m.E 1 ≠ s.zero)
    (hprod : s.mul m.mu0 m.eps0 ≠ s.zero) :
    s.mul ω ω = s.mul (s.mul m.c m.c) (s.mul k k) := by
  have hd := pw_dispersion m k ω hF hA hE1
  have hws := wave_speed m hprod
  have hcalc : s.mul (s.mul m.c m.c) (s.mul k k) = s.mul ω ω := calc
    s.mul (s.mul m.c m.c) (s.mul k k)
      = s.mul (s.mul m.c m.c)
          (s.mul (s.mul m.mu0 m.eps0) (s.mul ω ω)) := by rw [hd]
    _ = s.mul (s.mul (s.mul m.c m.c) (s.mul m.mu0 m.eps0)) (s.mul ω ω) :=
        (s.mul_assoc (s.mul m.c m.c) (s.mul m.mu0 m.eps0) (s.mul ω ω)).symm
    _ = s.mul s.one (s.mul ω ω) := by rw [hws]
    _ = s.mul ω ω := s.one_mul (s.mul ω ω)
  exact hcalc.symm

/-- The phase-speed fact, squared form: `(omega / k)^2 = c^2`
    for `k ≠ 0`. The pilot's scalars carry no square root and
    no sign for `c`, so the squared form is the statement this
    file proves; `omega = c * k` up to the sign of the mode is
    the unsquared reading. -/
theorem pw_phase_speed_sq (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B)
    (hA : cross s (waveVectorX s k) m.B
      = (vec3Vops s).scale (s.neg (s.mul (s.mul m.mu0 m.eps0) ω)) m.E)
    (hE1 : m.E 1 ≠ s.zero)
    (hprod : s.mul m.mu0 m.eps0 ≠ s.zero)
    (hk : k ≠ s.zero) :
    s.mul (s.mul ω (s.inv k)) (s.mul ω (s.inv k)) = s.mul m.c m.c := by
  have hsq := pw_wave_speed_sq m k ω hF hA hE1 hprod
  have hinv : s.mul (s.mul k k) (s.mul (s.inv k) (s.inv k)) = s.one := by
    calc s.mul (s.mul k k) (s.mul (s.inv k) (s.inv k))
        = s.mul k (s.mul k (s.mul (s.inv k) (s.inv k))) :=
          s.mul_assoc k k (s.mul (s.inv k) (s.inv k))
      _ = s.mul k (s.mul (s.mul k (s.inv k)) (s.inv k)) := by
          rw [← s.mul_assoc k (s.inv k) (s.inv k)]
      _ = s.mul k (s.mul s.one (s.inv k)) := by
          rw [s.mul_inv_cancel k hk]
      _ = s.mul k (s.inv k) := by rw [s.one_mul]
      _ = s.one := s.mul_inv_cancel k hk
  calc s.mul (s.mul ω (s.inv k)) (s.mul ω (s.inv k))
      = s.mul (s.mul ω ω) (s.mul (s.inv k) (s.inv k)) :=
        pw_mul_mul_mul ω (s.inv k) ω (s.inv k)
    _ = s.mul (s.mul (s.mul m.c m.c) (s.mul k k))
          (s.mul (s.inv k) (s.inv k)) := by rw [hsq]
    _ = s.mul (s.mul m.c m.c)
          (s.mul (s.mul k k) (s.mul (s.inv k) (s.inv k))) :=
        s.mul_assoc (s.mul m.c m.c) (s.mul k k)
          (s.mul (s.inv k) (s.inv k))
    _ = s.mul (s.mul m.c m.c) s.one := by rw [hinv]
    _ = s.mul m.c m.c := s.mul_one (s.mul m.c m.c)

/-- The amplitude relation, squared: the Faraday mode equation
    gives `omega^2 * (B 2)^2 = k^2 * (E 1)^2`, the component form
    of `|B| = |E| / c` once the dispersion relation is used. -/
theorem pw_amplitude_sq (m : MaxwellSystem d) (k ω : R)
    (hF : cross s (waveVectorX s k) m.E = (vec3Vops s).scale ω m.B) :
    s.mul (s.mul ω ω) (s.mul (m.B 2) (m.B 2))
      = s.mul (s.mul k k) (s.mul (m.E 1) (m.E 1)) := by
  have hB2 := pw_faraday_two m k ω hF
  calc s.mul (s.mul ω ω) (s.mul (m.B 2) (m.B 2))
      = s.mul (s.mul ω (m.B 2)) (s.mul ω (m.B 2)) :=
        pw_mul_mul_mul ω ω (m.B 2) (m.B 2)
    _ = s.mul (s.mul k (m.E 1)) (s.mul k (m.E 1)) := by rw [hB2]
    _ = s.mul (s.mul k k) (s.mul (m.E 1) (m.E 1)) :=
        pw_mul_mul_mul k (m.E 1) k (m.E 1)

end PlaneWaveSpeed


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
#print axioms pw_sub_zero
#print axioms pw_zero_sub
#print axioms pw_sub_self
#print axioms pw_eq_zero_of_neg_eq_zero
#print axioms pw_mul_cancel_right
#print axioms pw_mul_mul_mul
#print axioms waveVectorX_zero
#print axioms waveVectorX_one
#print axioms waveVectorX_two
#print axioms cross_waveVectorX_zero
#print axioms cross_waveVectorX_one
#print axioms cross_waveVectorX_two
#print axioms dot_waveVectorX
#print axioms pw_faraday_two
#print axioms pw_faraday_one
#print axioms pw_B_zero
#print axioms pw_E_zero
#print axioms pw_dot_waveVectorX_E
#print axioms pw_dot_waveVectorX_B
#print axioms pw_ampere_one
#print axioms pw_dispersion_mul
#print axioms pw_dispersion
#print axioms pw_wave_speed_sq
#print axioms pw_phase_speed_sq
#print axioms pw_amplitude_sq

end LeanEM

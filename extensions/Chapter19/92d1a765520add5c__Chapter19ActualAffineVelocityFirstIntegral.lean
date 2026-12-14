import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cannas §19.4, Case 2: a first-integral and an endpoint obstruction
for the literal printed skew equations, also when the matrix is singular.
The fixed-endpoint existence example concerns the author's following
nonlinear-dependence remark, not minimization or the regular IVP. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Module
open scoped ContDiff Matrix

namespace CannasHarness.Smooth.Ch19AffineVelocityFirstIntegral

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual row i, column j in the book's Case 2. -/
def velocitySkew (e : Basis ι ℝ E) (A : ι → E → ℝ) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (A i) x (e j) - fderiv ℝ (A j) x (e i)

theorem velocitySkew_transpose (e : Basis ι ℝ E) (A : ι → E → ℝ) (x : E) :
    (velocitySkew e A x)ᵀ = -velocitySkew e A x := by
  ext i j
  change fderiv ℝ (A j) x (e i) - fderiv ℝ (A i) x (e j) =
    -(fderiv ℝ (A i) x (e j) - fderiv ℝ (A j) x (e i))
  ring

/-- The printed nonsingularity premise cannot hold in odd dimension. -/
theorem velocitySkew_odd_det_eq_zero [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ E) (A : ι → E → ℝ) (x : E) (hodd : Odd (Fintype.card ι)) :
    (velocitySkew e A x).det = 0 := by
  have hd :
      (velocitySkew e A x).det = (-(velocitySkew e A x)).det := by
    rw [← velocitySkew_transpose e A x, Matrix.det_transpose]
  rw [Matrix.det_neg, hodd.neg_one_pow] at hd
  linarith

variable [Fintype ι]

/-- Pairing the actual printed matrix times a velocity with that same
velocity gives zero, with no choice of metric and no invertibility. -/
theorem velocitySkew_self_cancel (e : Basis ι ℝ E) (A : ι → E → ℝ) (x v : E) :
    (∑ i : ι, e.repr v i * (∑ j : ι, velocitySkew e A x i j * e.repr v j)) = 0 := by
  let S (i j : ι) := e.repr v i * (velocitySkew e A x i j * e.repr v j)
  have hS (i j : ι) : S j i = -(S i j) := by
    dsimp [S, velocitySkew]
    ring
  have hswap : (∑ i : ι, ∑ j : ι, S i j) = ∑ i : ι, ∑ j : ι, S j i :=
    Finset.sum_comm
  have hneg : (∑ i : ι, ∑ j : ι, S j i) = -(∑ i : ι, ∑ j : ι, S i j) := by
    calc
      _ = ∑ i : ι, ∑ j : ι, -S i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hS i j)
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hz : (∑ i : ι, ∑ j : ι, S i j) = 0 := by
    have hh := hswap.trans hneg
    linarith
  simpa only [S, Finset.mul_sum] using hz

/-- The literal Case 2 scalar row equations, evaluated on an actual
velocity in the original finite basis. -/
def SatisfiesPrintedRows (e : Basis ι ℝ E) (P : E → ℝ) (A : ι → E → ℝ) (x v : E) : Prop :=
  ∀ i : ι, fderiv ℝ P x (e i) =
    ∑ j : ι, velocitySkew e A x i j * e.repr v j

theorem original_affine_row_velocity_annihilation
    (e : Basis ι ℝ E) {P : E → ℝ} {A : ι → E → ℝ} {x v : E}
    (hrows : SatisfiesPrintedRows e P A x v) : fderiv ℝ P x v = 0 := by
  calc
    fderiv ℝ P x v = ∑ i : ι, e.repr v i * fderiv ℝ P x (e i) := by
      conv_lhs => rw [← e.sum_repr v]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = ∑ i : ι, e.repr v i * (∑ j : ι, velocitySkew e A x i j * e.repr v j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrows i]
    _ = 0 := velocitySkew_self_cancel e A x v

theorem original_affine_first_integral_hasDerivAt
    (e : Basis ι ℝ E) {P : E → ℝ} {A : ι → E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hP : DifferentiableAt ℝ P (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (hrows : SatisfiesPrintedRows e P A (γ t) (deriv γ t)) :
    HasDerivAt (P ∘ γ) 0 t := by
  have h := hP.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [original_affine_row_velocity_annihilation e hrows] at h
  exact h

/-- Actual physical endpoint obstruction from the Case 2 equations: the
zeroth-order coefficient (F_0) is constant along an entire true solution.
Only its chart domain is used. -/
theorem original_affine_first_integral_on_interval
    (e : Basis ι ℝ E) {U : Set E} {P : E → ℝ} {A : ι → E → ℝ} {γ : ℝ → E}
    {a b : ℝ} (hU : IsOpen U) (hP : DifferentiableOn ℝ P U)
    (hγ : ContinuousOn γ (Icc a b)) (hγU : MapsTo γ (Icc a b) U)
    (hγ' : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hrows : ∀ t ∈ Ioo a b, SatisfiesPrintedRows e P A (γ t) (deriv γ t)) :
    ∀ t ∈ Icc a b, P (γ t) = P (γ a) := by
  have hh : ContinuousOn (P ∘ γ) (Icc a b) := hP.continuousOn.comp hγ hγU
  have hz (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P ∘ γ) 0 t :=
    original_affine_first_integral_hasDerivAt e
      ((hP _ (hγU (Ioo_subset_Icc_self ht))).differentiableAt
        (hU.mem_nhds (hγU (Ioo_subset_Icc_self ht))))
      (hγ' t ht) (hrows t ht)
  intro r hr
  rcases eq_or_lt_of_le hr.1 with he | har
  · rw [← he]
  have hsub : Ioo a r ⊆ Ioo a b := Ioo_subset_Ioo_right hr.2
  obtain ⟨c,hc,hs⟩ := exists_deriv_eq_slope (P ∘ γ) har
    (hh.mono (Icc_subset_Icc_right hr.2))
    (fun s hs => (hz s (hsub hs)).differentiableAt.differentiableWithinAt)
  rw [(hz c (hsub hc)).deriv] at hs
  have he := (div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr har.ne')
  exact sub_eq_zero.mp he

theorem original_affine_distinct_level_endpoints_impossible
    (e : Basis ι ℝ E) {U : Set E} {P : E → ℝ} {A : ι → E → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hP : DifferentiableOn ℝ P U)
    {p q : E} (hne : P p ≠ P q) :
    ¬∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ ContinuousOn γ (Icc a b) ∧
      MapsTo γ (Icc a b) U ∧ (∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t) ∧
      ∀ t ∈ Ioo a b, SatisfiesPrintedRows e P A (γ t) (deriv γ t) := by
  rintro ⟨γ, hp, hq, hc, hm, hd, hrows⟩
  have h := original_affine_first_integral_on_interval e hU hP hc hm hd hrows b
    ⟨hab, le_rfl⟩
  rw [hp, hq] at h
  exact hne h.symm

/-- Truly linear in velocity, but degenerate. Not an example of the
book's invertible skew hypothesis. -/
def pureVelocityLagrangian (_x v : ℝ) : ℝ := v

theorem pureVelocityLagrangian_momentum (x v : ℝ) :
    deriv (pureVelocityLagrangian x) v = 1 := by
  exact (hasDerivAt_id v).deriv

theorem pureVelocityLagrangian_zero_position (x v : ℝ) :
    deriv (fun y => pureVelocityLagrangian y v) x = 0 := by
  exact (hasDerivAt_const x v).deriv

/-- For the literal L(x,v)=v the genuine scalar Euler–Lagrange equation
is 0=0. Every pair of endpoints is attainable on every positive clock;
no nonlinearity in velocity is needed for this degenerate assertion. -/
theorem affine_degenerate_actual_all_endpoints {a b : ℝ} (hab : a < b) (p q : ℝ) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ γ a = p ∧ γ b = q ∧ ∀ t : ℝ,
      HasDerivAt (fun s => deriv (pureVelocityLagrangian (γ s)) (deriv γ s))
        (deriv (fun x => pureVelocityLagrangian x (deriv γ t)) (γ t)) t := by
  refine ⟨fun t => p + ((t-a)/(b-a))*(q-p), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).mul contDiff_const)
  · simp
  · change p + ((b-a)/(b-a))*(q-p) = q
    rw [div_self (sub_ne_zero.mpr hab.ne')]
    ring
  · intro t
    have hm : (fun s => deriv (pureVelocityLagrangian (p + ((s-a)/(b-a))*(q-p)))
      (deriv (fun r => p + ((r-a)/(b-a))*(q-p)) s)) = fun _ : ℝ => (1 : ℝ) :=
      funext fun _ => pureVelocityLagrangian_momentum _ _
    rw [hm, pureVelocityLagrangian_zero_position]
    exact hasDerivAt_const t 1

#print axioms velocitySkew_transpose
#print axioms velocitySkew_odd_det_eq_zero
#print axioms velocitySkew_self_cancel
#print axioms original_affine_row_velocity_annihilation
#print axioms original_affine_first_integral_hasDerivAt
#print axioms original_affine_first_integral_on_interval
#print axioms original_affine_distinct_level_endpoints_impossible
#print axioms pureVelocityLagrangian_momentum
#print axioms pureVelocityLagrangian_zero_position
#print axioms affine_degenerate_actual_all_endpoints

end CannasHarness.Smooth.Ch19AffineVelocityFirstIntegral

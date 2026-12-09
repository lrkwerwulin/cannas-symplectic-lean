import CannasHarness.CodexAIGCUnnumbered04MixedHessianOmega
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Newton–Hamilton equivalence in Euclidean space
Cannas da Silva §19.1, physical PDF 121:b013–b015
(recalling the coordinate formula of §18.2). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch19Newton

abbrev Configuration := EuclideanSpace ℝ (Fin 3)

/-- Classical energy in Euclidean `(q,p)` coordinates, identifying
momentum covectors with vectors by the Euclidean metric. -/
def energy (mass : ℝ) (V : Configuration → ℝ) (qp : Configuration × Configuration) : ℝ :=
  ‖qp.2‖ ^ 2 / (2 * mass) + V qp.1

/-- Hamilton's momentum equation tests the differential of potential
energy against every displacement, avoiding any choice of coordinates. -/
def MomentumEquation (mass : ℝ) (V : Configuration → ℝ)
    (q : ℝ → Configuration) (t : ℝ) : Prop :=
  ∀ u : Configuration,
    innerSL ℝ (mass • deriv (deriv q) t) u = -fderiv ℝ V (q t) u

/-- Newton's second-order equation is equivalent at every time to the
two first-order Hamilton equations on the specified momentum lift
`p(t) = m q′(t)`. -/
theorem newton_iff_firstOrder (mass : ℝ) (hm : mass ≠ 0)
    (V : Configuration → ℝ) (q : ℝ → Configuration) (t : ℝ)
    (hq : DifferentiableAt ℝ (deriv q) t) :
    MomentumEquation mass V q t ↔
    (let p := fun s ↦ mass • deriv q s
     deriv q t = mass⁻¹ • p t ∧
       ∀ u : Configuration, innerSL ℝ (deriv p t) u = -fderiv ℝ V (q t) u) := by
  have hd : deriv (fun s ↦ mass • deriv q s) t = mass • deriv (deriv q) t :=
    (hq.hasDerivAt.const_smul mass).deriv
  dsimp only
  rw [hd, smul_smul, inv_mul_cancel₀ hm, one_smul]
  simp [MomentumEquation]

/-- Differential of the actual kinetic-plus-potential energy. -/
theorem energy_fderiv_apply (mass : ℝ) (hm : mass ≠ 0) (V : Configuration → ℝ)
    (z w : Configuration × Configuration) (hV : DifferentiableAt ℝ V z.1) :
    fderiv ℝ (energy mass V) z w =
      innerSL ℝ w.2 (mass⁻¹ • z.2) + fderiv ℝ V z.1 w.1 := by
  let P := ContinuousLinearMap.snd ℝ Configuration Configuration
  let Q := ContinuousLinearMap.fst ℝ Configuration Configuration
  have hp := ((hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z P.hasFDerivAt).const_mul
    (2 * mass)⁻¹
  have hv := hV.hasFDerivAt.comp z Q.hasFDerivAt
  have h := (hp.add hv).fderiv
  rw [show energy mass V = (fun x ↦ (2 * mass)⁻¹ * ‖x.2‖ ^ 2 + V x.1) from
    funext (fun _ ↦ by simp only [energy, div_eq_inv_mul])]
  change fderiv ℝ (fun x : Configuration × Configuration ↦ (2 * mass)⁻¹ * ‖x.2‖ ^ 2 + V x.1) z = _ at h
  rw [h]
  simp [P, Q, real_inner_comm z.2 w.2]
  field_simp

/-- Hamilton's vector equation is read in the actual canonical
cotangent coordinate two-form, with the positive sign `ι_X ω = dH`. -/
def CanonicalHamiltonEquation (mass : ℝ) (V : Configuration → ℝ)
    (z v : Configuration × Configuration) : Prop :=
  ∀ w : Configuration × Configuration,
    generatingCoordinateOmega Configuration
      ![(v.1, innerSL ℝ v.2), (w.1, innerSL ℝ w.2)] =
      fderiv ℝ (energy mass V) z w

/-- The coordinate equations are precisely the contraction equation
for the canonical two-form and the textbook Hamiltonian. -/
theorem canonicalHamiltonEquation_iff (mass : ℝ) (hm : mass ≠ 0)
    (V : Configuration → ℝ) (z v : Configuration × Configuration)
    (hV : DifferentiableAt ℝ V z.1) :
    CanonicalHamiltonEquation mass V z v ↔
      v.1 = mass⁻¹ • z.2 ∧
      ∀ u : Configuration, innerSL ℝ v.2 u = -fderiv ℝ V z.1 u := by
  unfold CanonicalHamiltonEquation
  simp only [generatingCoordinateOmega_eval, energy_fderiv_apply mass hm V z _ hV]
  constructor
  · intro h
    have hpos (u : Configuration) := h (0, u)
    simp only [ContinuousLinearMap.map_zero, sub_zero, add_zero] at hpos
    have hvel : v.1 = mass⁻¹ • z.2 := by
      apply sub_eq_zero.mp
      let d : Configuration := v.1 - mass⁻¹ • z.2
      have hh := hpos d
      change @inner ℝ Configuration _ d v.1 = @inner ℝ Configuration _ d (mass⁻¹ • z.2) at hh
      have hz : @inner ℝ Configuration _ d d = 0 := by
        change @inner ℝ Configuration _ d (v.1 - mass⁻¹ • z.2) = 0
        rw [inner_sub_right, hh, sub_self]
      exact inner_self_eq_zero.mp hz
    refine ⟨hvel, fun u ↦ ?_⟩
    have hneg := h (u, 0)
    simpa using congrArg Neg.neg hneg
  · rintro ⟨hv, hp⟩ w
    rw [hv, hp]
    ring

/-- Newton's equation and the literal canonical Hamilton equation
agree on the momentum-lift trajectory at every eligible time. -/
theorem newton_iff_canonicalHamilton (mass : ℝ) (hm : mass ≠ 0)
    (V : Configuration → ℝ) (q : ℝ → Configuration) (t : ℝ)
    (hq : DifferentiableAt ℝ (deriv q) t) (hV : DifferentiableAt ℝ V (q t)) :
    MomentumEquation mass V q t ↔
      CanonicalHamiltonEquation mass V (q t, mass • deriv q t)
        (deriv q t, deriv (fun s ↦ mass • deriv q s) t) := by
  rw [canonicalHamiltonEquation_iff mass hm V _ _ hV]
  exact newton_iff_firstOrder mass hm V q t hq

#print axioms energy
#print axioms MomentumEquation
#print axioms newton_iff_firstOrder
#print axioms energy_fderiv_apply
#print axioms CanonicalHamiltonEquation
#print axioms canonicalHamiltonEquation_iff
#print axioms newton_iff_canonicalHamilton
end CannasHarness.Smooth.Ch19Newton

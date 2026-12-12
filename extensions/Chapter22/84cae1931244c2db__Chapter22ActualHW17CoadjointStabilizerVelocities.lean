import CannasHarness.Chapter22ActualHW17CoadjointDifferential
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual stabilizer in a native real Lie group is closed, and the
kernel of the true orbit derivative consists precisely of velocities of
curves in that stabilizer near the identity. No manifold structure on the
stabilizer or the orbit image is assumed or manufactured here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Filter Function Set
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "D" => (E →L[ℝ] ℝ)
local notation "JD" => 𝓘(ℝ,D)
local notation "JR" => 𝓘(ℝ,ℝ)

theorem actualCoadjointOrbit_smooth (ξ : D) :
    ContMDiff I JD ∞ (fun g : G => actualCoadjoint I g ξ) :=
  (actualCoadjoint_smooth (G := G) I).comp (contMDiff_id.prodMk contMDiff_const)

/-- The actual subgroup (not just the kernel of a left-linear form). -/
def actualCoadjointStabilizer (ξ : D) : Subgroup G :=
  letI : MulAction G D := actualCoadjointAction I
  MulAction.stabilizer G ξ

@[simp] theorem actualCoadjointStabilizer_mem (ξ : D) (g : G) :
    g ∈ actualCoadjointStabilizer (G := G) I ξ ↔ actualCoadjoint I g ξ = ξ := Iff.rfl

theorem actualCoadjointStabilizer_isClosed (ξ : D) :
    IsClosed (actualCoadjointStabilizer (G := G) I ξ : Set G) := by
  change IsClosed {g : G | actualCoadjoint I g ξ = ξ}
  exact isClosed_eq (actualCoadjointOrbit_smooth (G := G) I ξ).continuous continuous_const

/-- A continuous dual operator, obtained by dualizing the genuine inverse
adjoint linear operator of the group element. -/
def actualCoadjointOperator (g : G) : D →L[ℝ] D :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip (actualAdjoint I g⁻¹)

omit [LieGroup I ∞ G] in
@[simp] theorem actualCoadjointOperator_apply (g : G) (ξ : D) :
    actualCoadjointOperator I g ξ = actualCoadjoint I g ξ := rfl

/-- Differentiate the orbit map after actual left translation in the Lie
group: no regular-level or immersed-orbit assumption is needed. -/
theorem actualCoadjointOrbit_transport (ξ : D) (g : G) :
    let C : G → D := fun h => actualCoadjoint I h ξ
    (mfderiv I JD C g).comp (mfderiv I I (fun h : G => g*h) 1) =
      (actualCoadjointOperator I g).comp (actualCoadjointOrbitDerivative (G := G) I ξ) := by
  let C : G → D := fun h => actualCoadjoint I h ξ
  let L : G → G := fun h => g*h
  let A := actualCoadjointOperator I g
  have hC (h : G) : MDifferentiableAt I JD C h :=
    (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I I L 1 :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt JD JD A (C 1) :=
    (A.hasFDerivAt (x := C 1)).hasMFDerivAt.mdifferentiableAt
  have eA : mfderiv JD JD A (C 1) = A := by
    rw [mfderiv_eq_fderiv]
    exact A.hasFDerivAt.fderiv
  have hL1 : L 1 = g := mul_one g
  have lh := mfderiv_comp_of_eq (hC g) hL hL1
  have rh := mfderiv_comp (1 : G) hA (hC 1)
  have hEq : C ∘ L = A ∘ C := by
    funext h
    exact actualCoadjoint_mul I g h ξ
  rw [← hEq,lh,hL1,eA] at rh
  exact rh

theorem actualCoadjointOrbit_transport_apply (ξ : D) (g : G) (X : GroupLieAlgebra I G) :
    mfderiv I JD (fun h : G => actualCoadjoint I h ξ) g (mulInvariantVectorField X g) =
      actualCoadjoint I g (actualCoadjointOrbitDerivative (G := G) I ξ X) := by
  have h := actualCoadjointOrbit_transport I ξ g
  exact congrArg (fun P : E →L[ℝ] D => P X) h

variable [CompleteSpace E] [I.Boundaryless]

/-- Exact tangent-by-curves characterization at the identity of the actual
closed stabilizer. The local curves are obtained from the native existence
theorem for the left-invariant field, not supplied as hypotheses. -/
theorem actualCoadjointStabilizer_velocity_iff (ξ : D) (X : GroupLieAlgebra I G) :
    actualCoadjointOrbitDerivative (G := G) I ξ X = 0 ↔
      ∃ γ : ℝ → G, γ 0 = 1 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ actualCoadjointStabilizer (G := G) I ξ) ∧
        HasMFDerivAt JR I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  let C : G → D := fun h => actualCoadjoint I h ξ
  have hC (g : G) : MDifferentiableAt I JD C g :=
    (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt.mdifferentiableAt (by simp)
  constructor
  · intro hX
    letI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
    have hV : ContMDiffAt I I.tangent 1
        (fun g : G => (mulInvariantVectorField X g : TangentBundle I G)) (1 : G) :=
      (contMDiffAt_mulInvariantVectorField X).of_le (by simp [minSmoothness_of_isRCLikeNormedField])
    obtain ⟨γ,hγ,hint⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (0 : ℝ) hV
      (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
    obtain ⟨ε,hε,hInt⟩ := isMIntegralCurveAt_iff'.mp hint
    let s := Metric.ball (0 : ℝ) ε
    have hs0 : (0 : ℝ) ∈ s := Metric.mem_ball_self hε
    have hV0 : mulInvariantVectorField X (γ 0) = X := by
      rw [hγ]
      change mfderiv I I (fun h : G => 1*h) 1 X = X
      have h : (fun h : G => 1*h) = id := by funext t; simp
      rw [h,mfderiv_id]
      rfl
    have hcurve0 := (hInt 0 hs0).hasMFDerivAt (Metric.ball_mem_nhds _ hε)
    rw [hV0] at hcurve0
    have hzero (t : ℝ) (ht : t ∈ s) :
        HasFDerivWithinAt (C ∘ γ) (0 : ℝ →L[ℝ] D) s t := by
      have hv := hInt t ht
      have hh := ((hC (γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t hv).hasFDerivWithinAt
      let P : E →L[ℝ] D := mfderiv I JD C (γ t)
      let U : E := mulInvariantVectorField X (γ t)
      change HasFDerivWithinAt (C ∘ γ) (P.comp ((1 : ℝ →L[ℝ] ℝ).smulRight U)) s t at hh
      have hPU : P U = 0 := by
        change mfderiv I JD C (γ t) (mulInvariantVectorField X (γ t)) = 0
        rw [actualCoadjointOrbit_transport_apply I ξ (γ t) X,hX]
        rfl
      have hz : P.comp ((1 : ℝ →L[ℝ] ℝ).smulRight U) = 0 := by
        apply ContinuousLinearMap.ext
        intro r
        change P (r • U) = 0
        rw [map_smul,hPU,smul_zero]
      rwa [hz] at hh
    have hconv : Convex ℝ s := convex_ball _ _
    have hz : ∀ t ∈ s, fderivWithin ℝ (C ∘ γ) s t = 0 := fun t ht =>
      (hzero t ht).fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt ht)
    have hconst (t : ℝ) (ht : t ∈ s) : C (γ t) = ξ := by
      have he := hconv.is_const_of_fderivWithin_eq_zero
        (fun r hr => (hzero r hr).differentiableWithinAt) hz ht hs0
      change C (γ t) = C (γ 0) at he
      rw [he,hγ]
      exact actualCoadjoint_one I ξ
    refine ⟨γ,hγ,?_,hcurve0⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact (actualCoadjointStabilizer_mem I ξ (γ t)).mpr (hconst t ht)
  · rintro ⟨γ,hγ,hfix,hvel⟩
    have hh := ((hC (γ 0)).hasMFDerivAt.comp 0 hvel).hasFDerivAt.fderiv
    have he : C ∘ γ =ᶠ[𝓝 0] (fun _ : ℝ => ξ) :=
      hfix.mono fun t ht => (actualCoadjointStabilizer_mem I ξ (γ t)).mp ht
    have h0 : fderiv ℝ (fun _ : ℝ => ξ) (0 : ℝ) = 0 := (hasFDerivAt_const ξ 0).fderiv
    rw [he.fderiv_eq,h0] at hh
    have hv := congrArg (fun P : ℝ →L[ℝ] D => P 1) hh.symm
    let P : E →L[ℝ] D := mfderiv I JD C (γ 0)
    change P ((1 : ℝ) • (show E from X)) = 0 at hv
    rw [one_smul] at hv
    change mfderiv I JD C (γ 0) X = 0 at hv
    rwa [hγ] at hv

#print axioms actualCoadjointStabilizer_isClosed
#print axioms actualCoadjointOrbit_transport
#print axioms actualCoadjointStabilizer_velocity_iff
end CannasHarness.Smooth.Ch22HW17.NativeGroup

import CannasHarness.Chapter30ActualNativePhaseLevelJetRadical

/-! The pointwise reduced two-form on the actual regular moment
constraint quotient: genuine kernel of the original native moment jet,
quotiented by the actual native orbit jet image. Both sides of the
signed form descend, and nondegeneracy follows from the exact radical.
No smooth quotient atlas, coarea, or volume claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2550000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseTangentReduction
open Ch30ActualTopWedge

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "TD" => (D→L[ℝ]ℝ)

def actualNativePhaseLevelJetModule (μ : M→TD) (p : M) : Submodule ℝ E :=
  (actualNativePhaseMomentJet (E:=E) μ p).toLinearMap.ker

def actualNativePhaseVerticalJetModule
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    Submodule ℝ (actualNativePhaseLevelJetModule (E:=E) μ p) :=
  ((actualNativePhaseOrbitJet ψ p).toLinearMap.codRestrict _
    (fun a=>actual_native_phase_orbit_jet_in_level_kernel ψ w μ hμ p a)).range

abbrev ActualNativePhaseReducedTangent
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :=
  (actualNativePhaseLevelJetModule (E:=E) μ p) ⧸ actualNativePhaseVerticalJetModule ψ w μ hμ p

theorem actual_native_phase_vertical_jet_mem
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) (u : actualNativePhaseLevelJetModule (E:=E) μ p) :
    u∈actualNativePhaseVerticalJetModule ψ w μ hμ p ↔
      ∃ a : D,actualNativePhaseOrbitJet ψ p a=u.val := by
  exact ⟨fun ⟨a,ha⟩=>⟨a,congrArg Subtype.val ha⟩,fun ⟨a,ha⟩=>⟨a,Subtype.ext ha⟩⟩

def actualNativePhaseLevelJetBilinear
    (w : SymplecticForm E M) (μ : M→TD) (p : M) :
    LinearMap.BilinForm ℝ (actualNativePhaseLevelJetModule (E:=E) μ p) :=
  (actualNativePhaseTwoBilinear w p).compl₁₂ (actualNativePhaseLevelJetModule (E:=E) μ p).subtype
    (actualNativePhaseLevelJetModule (E:=E) μ p).subtype

theorem actual_native_phase_level_bilinear_vertical_left
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (u v : actualNativePhaseLevelJetModule (E:=E) μ p)
    (hu : u∈actualNativePhaseVerticalJetModule ψ w μ hμ p) :
    actualNativePhaseLevelJetBilinear w μ p u v=0 := by
  obtain ⟨a,ha⟩ := (actual_native_phase_vertical_jet_mem ψ w μ hμ p u).1 hu
  change actualNativePhaseTwoBilinear w p u.val v.val=0
  have hV : actualNativePhaseMomentJet (E:=E) μ p v.val=0 := v.property
  rw [←ha,←actual_native_phase_signed_moment_jet ψ w μ hμ p a v.val, hV,zero_apply]

private theorem actual_level_bilinear_alt
    (w : SymplecticForm E M) (μ : M→TD) (p : M) :
    (actualNativePhaseLevelJetBilinear w μ p).IsAlt :=
  fun u=>actual_alternating_two_bilin_isAlt (w.form p).toAlternatingMap u.val

/-- Lift both slots through the actual vertical tangent module.
The original signed evaluation, not only a determinant, descends. -/
def actualNativePhaseReducedTangentForm
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    LinearMap.BilinForm ℝ (ActualNativePhaseReducedTangent ψ w μ hμ p) := by
  let V := actualNativePhaseVerticalJetModule ψ w μ hμ p
  let b := actualNativePhaseLevelJetBilinear w μ p
  have hL : V≤b.ker := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    ext v
    exact actual_native_phase_level_bilinear_vertical_left ψ w μ hμ p u v hu
  let b₁ := V.liftQ b hL
  have hR : V≤b₁.flip.ker := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on V v (fun v₀=>?_ )
    change b v₀ u=0
    rw [←(actual_level_bilinear_alt w μ p).neg_eq u v₀,
      actual_native_phase_level_bilinear_vertical_left ψ w μ hμ p u v₀ hu,neg_zero]
  exact (V.liftQ b₁.flip hR).flip

theorem actual_native_phase_reduced_tangent_form_on_representatives
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (u v : actualNativePhaseLevelJetModule (E:=E) μ p) :
    actualNativePhaseReducedTangentForm ψ w μ hμ p
      (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)=
      Form.eval₂ w.form p u.val v.val := rfl

theorem actual_native_phase_reduced_tangent_form_alternating
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    (actualNativePhaseReducedTangentForm ψ w μ hμ p).IsAlt := by
  intro x
  refine Submodule.Quotient.induction_on (actualNativePhaseVerticalJetModule ψ w μ hμ p) x (fun u=>?_ )
  exact actual_level_bilinear_alt w μ p u

variable [FiniteDimensional ℝ D]

theorem actual_native_phase_reduced_tangent_form_nondegenerate
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hR : Surjective (actualNativePhaseMomentJet (E:=E) μ p))
    (x : ActualNativePhaseReducedTangent ψ w μ hμ p)
    (h : ∀ y,actualNativePhaseReducedTangentForm ψ w μ hμ p x y=0) : x=0 := by
  revert h
  refine Submodule.Quotient.induction_on (actualNativePhaseVerticalJetModule ψ w μ hμ p) x (fun u h=>?_ )
  have hN (v : E) (hv : actualNativePhaseMomentJet (E:=E) μ p v=0) :
      actualNativePhaseTwoBilinear w p u.val v=0 :=
    h (Submodule.Quotient.mk (⟨v,hv⟩ : actualNativePhaseLevelJetModule (E:=E) μ p))
  have hO := (actual_native_phase_moment_kernel_orthogonal_eq_orbit ψ w μ hμ p hR u.val).1 hN
  exact (Submodule.Quotient.mk_eq_zero (actualNativePhaseVerticalJetModule ψ w μ hμ p)).2
    ((actual_native_phase_vertical_jet_mem ψ w μ hμ p u).2 hO)

#print axioms actual_native_phase_vertical_jet_mem
#print axioms actual_native_phase_level_bilinear_vertical_left
#print axioms actualNativePhaseReducedTangentForm
#print axioms actual_native_phase_reduced_tangent_form_on_representatives
#print axioms actual_native_phase_reduced_tangent_form_alternating
#print axioms actual_native_phase_reduced_tangent_form_nondegenerate
end CannasHarness.Smooth.Ch30ActualPhaseTangentReduction

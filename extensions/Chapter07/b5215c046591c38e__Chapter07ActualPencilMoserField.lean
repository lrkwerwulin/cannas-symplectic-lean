import CannasHarness.Chapter16BanyagaConvexPencil
import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.Chapter10GrayStabilityComplete
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! Actual native Moser field and genuine compact-manifold integration.
The affine pencil's nondegeneracy and the smooth primitive are the original
Moser hypotheses; no inverse field, chart or flow provider is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07PencilMoserField
open Ch16BanyagaPencil Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
open Ch10GrayMoserFieldsRepair Ch10GrayFlowCoordinateRepair Ch10GrayStabilityComplete
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

private abbrev AltOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 1]→L[ℝ] ℝ

def formAt (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (t : ℝ) (ht : t∈timeInterval) : SymplecticForm E M :=
  ⟨pencil w₀ w₁ t,hW t ht⟩

def nativeField (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (t : ℝ) (p : M) : TangentSpace 𝓘(ℝ,E) p := by
  classical
  exact if ht : t∈timeInterval then
    (contractionEquiv (formAt w₀ w₁ hW t ht) p).symm (α p) else 0

theorem nativeField_at_interval (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (t : ℝ) (ht : t∈timeInterval) (p : M) :
    nativeField w₀ w₁ hW α t p =
      (contractionEquiv (formAt w₀ w₁ hW t ht) p).symm (α p) := by
  simp only [nativeField,dif_pos ht]

/-- Correct cohomology sign: dα=w₀-w₁ means i_Xω_t=α. -/
theorem nativeField_contraction (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (t : ℝ) (ht : t∈timeInterval) (p : M) (v : E) :
    Form.eval₂ (pencil w₀ w₁ t) p (nativeField w₀ w₁ hW α t p) v =
      Form.eval₁ α p v := by
  rw [nativeField_at_interval w₀ w₁ hW α t ht]
  have he := (contractionEquiv (formAt w₀ w₁ hW t ht) p).apply_symm_apply (α p)
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![v]) he

private def chartContraction (w : SymplecticForm E M) (p : M) (y : E) :
    E →L[ℝ] AltOne E :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1))
    (Form.inChart w.form p y)

private theorem chartContraction_eval (w : SymplecticForm E M) (p : M) (y u : E) :
    chartContraction w p y u =
      ((contractionEquiv w ((chartAt E p).symm y))
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y u)).compContinuousLinearMap
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y) := by
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form ((chartAt E p).symm y)
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  change (W.compContinuousLinearMap S).curryLeft u = (W.curryLeft (S u)).compContinuousLinearMap S
  exact ContinuousAlternatingMap.curryLeft_compContinuousLinearMap _ _ _

private theorem chartContraction_injective (w : SymplecticForm E M) (p : M) {y : E}
    (hy : y∈(chartAt E p).target) : Function.Injective (chartContraction w p y) := by
  let e := chartAt E p
  let q := e.symm y
  let he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  let S := he.symm.mfderiv hy
  intro u v huv
  rw [chartContraction_eval,chartContraction_eval] at huv
  apply S.injective
  apply (contractionEquiv w q).injective
  apply ContinuousAlternatingMap.ext
  intro a
  have hh := congrArg (fun b : AltOne E => b (fun i => S.symm (a i))) huv
  change (contractionEquiv w q) (S u) (fun i => S (S.symm (a i))) =
    (contractionEquiv w q) (S v) (fun i => S (S.symm (a i))) at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh

private theorem chartContraction_invertible (w : SymplecticForm E M) (p : M) {y : E}
    (hy : y∈(chartAt E p).target) : (chartContraction w p y).IsInvertible := by
  let C := contractionEquiv w ((chartAt E p).symm y)
  letI : FiniteDimensional ℝ (AltOne E) :=
    FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  let e := (chartContraction w p y).toLinearMap.linearEquivOfInjective
    (chartContraction_injective w p hy) C.finrank_eq
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Pointwise native inverse-contraction coordinates; no smoothness of α
is needed to prove this actual atlas transformation formula. -/
theorem inverseContraction_coordinate (w : SymplecticForm E M) (α : Form E M 1)
    (p q : M) (hq : q∈(chartAt E p).source) :
    chartDerivative p q ((contractionEquiv w q).symm (α q)) =
      (chartContraction w p (chartAt E p q)).inverse
        (Form.inChart α p (chartAt E p q)) := by
  let e := chartAt E p
  let he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  let D := he.mfderiv hq
  have htarget : e q∈e.target := e.map_source hq
  have hleft : e.symm (e q)=q := e.left_inv hq
  change D ((contractionEquiv w q).symm (α q)) =
    (chartContraction w p (e q)).inverse (Form.inChart α p (e q))
  symm
  apply ((chartContraction_invertible w p htarget).inverse_apply_eq).2
  rw [chartContraction_eval]
  have hs : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)
      (D ((contractionEquiv w q).symm (α q))) = (contractionEquiv w q).symm (α q) :=
    congrArg (fun f : E →L[ℝ] E => f ((contractionEquiv w q).symm (α q)))
      (he.symm_comp_deriv hq)
  rw [hs]
  symm
  change ((contractionEquiv w (e.symm (e q))) ((contractionEquiv w q).symm (α q))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)) =
    (α (e.symm (e q))).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q))
  rw [hleft,LinearEquiv.apply_symm_apply]

def coordinateContraction (w₀ w₁ : SymplecticForm E M) (p : M) (q : ℝ × E) :
    E →L[ℝ] AltOne E :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1))
    ((pencil w₀ w₁ q.1).inChart p q.2)

theorem coordinateContraction_joint_smooth (w₀ w₁ : SymplecticForm E M) (p : M) :
    ContDiffOn ℝ ∞ (coordinateContraction w₀ w₁ p)
      (timeInterval ×ˢ (chartAt E p).target) := by
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)
  have hC : ContDiff ℝ ∞ C :=
    LinearIsometry.contDiff (𝕜 := ℝ) (n := ∞)
      (E := E [⋀^Fin (1+1)]→L[ℝ] ℝ) (F := E →L[ℝ] AltOne E) (by exact C)
  exact hC.comp_contDiffOn (pencil_joint_smooth w₀ w₁ timeInterval p)

theorem nativeField_smooth_on_closed_time (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (hα : α.IsSmooth) :
    NativeFieldSmoothOnTime (nativeField w₀ w₁ hW α) := by
  intro p
  let U := (chartAt E p).target
  have hinv : ContDiffOn ℝ ∞ (fun q : ℝ × E => (coordinateContraction w₀ w₁ p q).inverse)
      (timeInterval ×ˢ U) := by
    intro q hq
    have hi : (coordinateContraction w₀ w₁ p q).IsInvertible :=
      chartContraction_invertible (formAt w₀ w₁ hW q.1 hq.1) p hq.2
    exact hi.contDiffAt_map_inverse.comp_contDiffWithinAt q
      (coordinateContraction_joint_smooth w₀ w₁ p q hq)
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × E => Form.inChart α p q.2)
      (timeInterval ×ˢ U) :=
    (hα p).comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hZ := hinv.clm_apply hA
  apply hZ.congr
  intro q hq
  rw [nativeField_at_interval w₀ w₁ hW α q.1 hq.1]
  have he := inverseContraction_coordinate (formAt w₀ w₁ hW q.1 hq.1) α p
    ((chartAt E p).symm q.2) ((chartAt E p).map_target hq.2)
  rw [(chartAt E p).right_inv hq.2] at he
  exact he

/-- Genuine GLOBAL compact-manifold integration of the actual Moser field,
not a local fixed-point correction or an assumed isotopy. Transport is next. -/
theorem exists_actual_pencil_integrating_isotopy [T2Space M] [CompactSpace M]
    (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (hα : α.IsSmooth) :
    ∃ ρ : Isotopy E M,
      SolvesIsotopyOn ρ (nativeField w₀ w₁ hW α) (Ioo (0 : ℝ) 1) :=
  native_closedStripIntegration _ (nativeField_smooth_on_closed_time w₀ w₁ hW α hα)

#print axioms nativeField_contraction
#print axioms inverseContraction_coordinate
#print axioms coordinateContraction_joint_smooth
#print axioms nativeField_smooth_on_closed_time
#print axioms exists_actual_pencil_integrating_isotopy
end CannasHarness.Smooth.Ch07PencilMoserField

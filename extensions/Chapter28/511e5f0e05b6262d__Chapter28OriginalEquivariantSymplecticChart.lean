import CannasHarness.Chapter28OriginalMoserSmoothInverse

/-! Actual ORIGINAL compact-group equivariant symplectic fixed-point
chart in arbitrary finite dimension. This is NOT a whole singular
orbit-neighborhood normal form or general Delzant Theorem28.2. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalEquivariantSymplecticChart
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualBochnerSymplecticModel
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Chapter28OriginalEquivariantMoserFlow
open CannasHarness.Chapter28OriginalMoserSmoothInverse
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

omit [FiniteDimensional ℝ E] in
private theorem comp_pair (A : Alt2) (L : E →L[ℝ] E) (a b : E) :
    A.compContinuousLinearMap L ![a,b] = A ![L a,L b] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- All local symplectic data are OUTPUTS from original geometry. The
constant model is the actual original form at the original tangent
frame, and the action is exactly the original derivative representation. -/
structure ActualEquivariantSymplecticFixedChart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (p : M) (hp : ∀ g : G, ψ.action g p = p) where
  model : LocalInvariantSymplecticModel ψ η p hp
  embedding : OpenPartialHomeomorph E M
  origin_mem : (0 : E) ∈ embedding.source
  center : embedding 0 = p
  smooth : ContMDiffOn I I ∞ embedding embedding.source
  inverse_smooth : ContMDiffOn I I ∞ embedding.symm embedding.target
  source_invariant : ∀ g x, fixedTangentRepresentation ψ p hp g x ∈ embedding.source ↔ x ∈ embedding.source
  equivariant : ∀ g x, x ∈ embedding.source →
    embedding (fixedTangentRepresentation ψ p hp g x) = ψ.action g (embedding x)
  fixed_derivative : HasFDerivAt (fun x : E ↦ model.chart (embedding x)) (ContinuousLinearMap.id ℝ E) 0
  symplectic_pullback : ∀ x ∈ embedding.source, Form.pullback embedding η.form x = modelCoefficient model 0

/-- RAW ORIGINAL: true equivariant symplectic local linearization at a
common compact-group fixed point. Smooth inverse, actual original form
transport and fixed-point derivative normalization are all constructed.
No Moser primitive, field, flow, chart or Darboux conclusion is supplied. -/
theorem exists_actual_original_equivariant_symplectic_chart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (hη : ψ.IsSymplectic η) :
    Nonempty (ActualEquivariantSymplecticFixedChart ψ η p hp) := by
  obtain ⟨C⟩ := exists_actual_original_equivariant_moser_flow ψ η p hp hη
  obtain ⟨e,he0,heSub,heCenter,heEq,heF,heI,heInv,heCov,heJet,hePull⟩ :=
    exists_actual_equivariant_moser_correction C
  let κ := C.package.model.chart
  let b := e.trans κ.symm
  have hMap (x : E) (hx : x ∈ e.source) : e x ∈ κ.target := by
    rw [heEq hx]
    exact C.package.subset_chart (actualTimeMap_stays C.localFlow 1
      (show (1 : ℝ) ∈ openWindow from ⟨by norm_num,by norm_num⟩) x (C.subset_flow_domain (heSub hx)))
  have hBS : b.source = e.source := inter_eq_left.mpr hMap
  have hb0 : (0 : E) ∈ b.source := by rw [hBS]; exact he0
  have hκ0 : κ.symm 0 = p := by
    rw [← C.package.model.center]
    exact κ.left_inv C.package.model.center_mem
  have hbCenter : b 0 = p := by change κ.symm (e 0) = p; rw [heCenter,hκ0]
  have hbF : ContMDiffOn I I ∞ b b.source :=
    C.package.model.inverse_smooth.comp (heF.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have hbI : ContMDiffOn I I ∞ b.symm b.target :=
    heI.comp (C.package.model.smooth.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have hBInv (g : G) (x : E) : fixedTangentRepresentation ψ p hp g x ∈ b.source ↔ x ∈ b.source := by
    rw [hBS]
    exact heInv g x
  have hBCov (g : G) (x : E) (hx : x ∈ b.source) :
      b (fixedTangentRepresentation ψ p hp g x) = ψ.action g (b x) := by
    have hxE : x ∈ e.source := hx.1
    have hκ : κ.symm (e x) ∈ κ.source := κ.map_target (hMap x hxE)
    have hAct : ψ.action g (κ.symm (e x)) ∈ κ.source :=
      (C.package.model.source_invariant g _).mpr hκ
    have hh := C.package.model.equivariant g (κ.symm (e x)) hκ
    rw [κ.right_inv (hMap x hxE)] at hh
    change κ.symm (e (fixedTangentRepresentation ψ p hp g x)) = ψ.action g (κ.symm (e x))
    rw [heCov g x hxE,← hh]
    exact κ.left_inv hAct
  have hJet : HasFDerivAt (fun x : E ↦ κ (b x)) (ContinuousLinearMap.id ℝ E) 0 := by
    have hEq : (fun x : E ↦ κ (b x)) =ᶠ[𝓝 0] e := by
      filter_upwards [b.open_source.mem_nhds hb0] with x hx
      exact κ.right_inv (hMap x hx.1)
    exact heJet.congr_of_eventuallyEq hEq
  refine ⟨⟨C.package.model,b,hb0,hbCenter,hbF,hbI,hBInv,hBCov,hJet,?_⟩⟩
  intro x hx
  have hxE : x ∈ e.source := hx.1
  have hED : MDifferentiableAt I I e x := (heF x hxE).contMDiffAt (e.open_source.mem_nhds hxE) |>.mdifferentiableAt (by simp)
  have hKD : MDifferentiableAt I I κ.symm (e x) :=
    (C.package.model.inverse_smooth (e x) (hMap x hxE)).contMDiffAt (κ.open_target.mem_nhds (hMap x hxE)) |>.mdifferentiableAt (by simp)
  have hDb : mfderiv I I b x = (mfderiv I I κ.symm (e x)).comp (mfderiv I I e x) := mfderiv_comp x hKD hED
  have hPair (u v : E) : Form.pullback b η.form x ![u,v] = modelCoefficient C.package.model 0 ![u,v] := by
    have H := congrArg (fun A : Alt2 ↦ A ![u,v]) (hePull x hxE)
    change ((modelCoefficient C.package.model (e x)).compContinuousLinearMap (mfderiv I I e x)) ![u,v] = _ at H
    erw [comp_pair (E := E)] at H
    change ((η.form (κ.symm (e x))).compContinuousLinearMap (mfderiv I I κ.symm (e x)))
      ![mfderiv I I e x u,mfderiv I I e x v] = _ at H
    erw [comp_pair (E := E)] at H
    change (η.form (b x)).compContinuousLinearMap (mfderiv I I b x) ![u,v] = _
    erw [comp_pair (E := E),hDb]
    exact H
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact hPair (v 0) (v 1)

end CannasHarness.Chapter28OriginalEquivariantSymplecticChart

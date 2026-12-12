import CannasHarness.Chapter28OriginalMoserFixedDerivative
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse

/-! Genuine normalized equivariant smooth Moser correction chart. Its
inverse is constructed by native IFT and exact smooth inverse shrink,
not included as a provider hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalMoserSmoothInverse
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28InvariantRadialPrimitive
open CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Chapter28OriginalEquivariantMoserFlow
open CannasHarness.Chapter28ActualFlowTwoFormVariation
open CannasHarness.Chapter28OriginalMoserPullbackConstancy
open CannasHarness.Chapter28OriginalMoserFixedDerivative
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

omit [IsTopologicalGroup G] in
/-- Actual native smooth local diffeomorphism, normalized derivative,
invariant source and exact full original-coordinate symplectic pullback.
The chart is the ACTUAL time-one Moser flow on its source. -/
theorem exists_actual_equivariant_moser_correction
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (C : ActualOriginalEquivariantMoserFlow ψ η p hp) :
    ∃ e : OpenPartialHomeomorph E E, (0 : E) ∈ e.source ∧ e.source ⊆ C.domain ∧ e 0 = 0 ∧
      EqOn e (fun x : E ↦ actualTimeMap C.localFlow (1,x)) e.source ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ g x, fixedTangentRepresentation ψ p hp g x ∈ e.source ↔ x ∈ e.source) ∧
      (∀ g x, x ∈ e.source → e (fixedTangentRepresentation ψ p hp g x) = fixedTangentRepresentation ψ p hp g (e x)) ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ x ∈ e.source, Form.pullback e (modelCoefficient C.package.model) x = modelCoefficient C.package.model 0 := by
  let R := fixedTangentRepresentation ψ p hp
  let f : E → E := fun x ↦ actualTimeMap C.localFlow (1,x)
  have hTime : (1 : ℝ) ∈ openWindow := ⟨by norm_num,by norm_num⟩
  have hf : ContDiff ℝ ∞ f := (actualTimeMap_smooth C.localFlow).comp (contDiff_const.prodMk contDiff_id)
  have hD : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 := actualTimeMap_fixed_derivative_identity C 1 hTime
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  let a₀ := hf.contDiffAt.toOpenPartialHomeomorph f (show HasFDerivAt f L.toContinuousLinearMap 0 from hD) (by simp)
  let a := a₀.restrOpen C.domain C.domain_open
  have ha : (0 : E) ∈ a.source :=
    ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source (show HasFDerivAt f L.toContinuousLinearMap 0 from hD) (by simp),C.origin_mem⟩
  have haF : ContMDiffOn I I ∞ a a.source := hf.contMDiff.contMDiffOn
  have hAD : L.toContinuousLinearMap = mfderiv I I a 0 := by
    rw [mfderiv_eq_fderiv]
    exact hD.fderiv.symm
  obtain ⟨b,hb,hbSub,hbEq,hbF,hbI⟩ := exists_smooth_inverse_shrink a 0 ha haF L hAD
  have hbFun : EqOn b f b.source := hbEq
  have hR : Continuous (fun g : G ↦ (R g).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
  have hJoint : Continuous (fun q : G × E ↦ R q.1 q.2) := (hR.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp b.open_source (0 : E) hb
  let U := invariantRadialDomain R r
  have hU : IsOpen U := invariantRadialDomain_isOpen R r hJoint
  have h0U : (0 : E) ∈ U := invariantRadialDomain_zero R hr
  have hUb : U ⊆ b.source := (invariantRadialDomain_subset_ball R r).trans hBall
  let e := b.restrOpen U hU
  have h0e : (0 : E) ∈ e.source := ⟨hb,h0U⟩
  have hES : e.source = U := inter_eq_right.mpr hUb
  have hEC : e.source ⊆ C.domain := fun x hx ↦ (hbSub hx.1).2
  have hEF : EqOn e f e.source := fun x hx ↦ hbFun hx.1
  have he0 : e 0 = 0 := (hEF h0e).trans (actualTimeMap_center C.localFlow 1 hTime)
  have hInv (g : G) (x : E) : R g x ∈ e.source ↔ x ∈ e.source := by
    rw [hES]
    exact invariantRadialDomain_invariant R r g x
  have hEq (g : G) (x : E) (hx : x ∈ e.source) : e (R g x) = R g (e x) := by
    rw [hEF ((hInv g x).mpr hx),hEF hx]
    exact (C.equivariant g 1 hTime x (hEC hx)).symm
  have hJet : HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0 :=
    hD.congr_of_eventuallyEq (eventuallyEq_of_mem (e.open_source.mem_nhds h0e) hEF)
  refine ⟨e,h0e,hEC,he0,hEF,hbF.mono (fun _ hx ↦ hx.1),hbI.mono (fun _ hx ↦ hx.1),hInv,hEq,hJet,?_⟩
  intro x hx
  have hGerm : e =ᶠ[𝓝 x] f := eventuallyEq_of_mem (e.open_source.mem_nhds hx) hEF
  have hDiff : mfderiv I I e x = mfderiv I I f x := hGerm.mfderiv_eq
  have hA1 : (fun y : E ↦ pencilForm (modelCoefficient C.package.model) (1,y)) = modelCoefficient C.package.model := by
    funext y
    simp [pencilForm]
  have hPair (v w : E) : Form.pullback e (modelCoefficient C.package.model) x ![v,w] =
      modelCoefficient C.package.model 0 ![v,w] := by
    have H := actual_original_moser_pullback_constant C hTime (C.subset_flow_domain (hEC hx)) v w
    dsimp only [actualTwoFormPullback] at H
    rw [hA1] at H
    change ((modelCoefficient C.package.model) (e x)).compContinuousLinearMap (mfderiv I I e x) ![v,w] = _
    rw [hEF hx,hDiff]
    exact H
  ext v
  have heV : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [heV]
  exact hPair (v 0) (v 1)

end CannasHarness.Chapter28OriginalMoserSmoothInverse

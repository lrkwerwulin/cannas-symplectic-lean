import CannasHarness.Chapter10ActualStrictLocalContactComparison
import CannasHarness.Chapter10ActualContactPlaqueCenterStandard

/-! The original actual contact Darboux chart in the actual original
model, not merely an abstract contact germ. The true Reeb plaque is
first linearly calibrated, then corrected by its actual strict flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Manifold Metric
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10ActualModelContactDarboux
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow Ch10ActualContactReebFlowbox
open Ch10ActualFlowboxExteriorData Ch10ActualContactPfaffProduct Ch10ActualContactPlaqueCenterStandard
open Ch10ActualStandardContactPfaff Ch10ActualStrictLocalContactComparison
open Ch10GrayNativeContactCoordinates

private theorem model_partial_trans_contDiff
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : OpenPartialHomeomorph X Y) (g : OpenPartialHomeomorph Y Z)
    (hf : ContDiffOn ℝ ∞ f f.source) (hf' : ContDiffOn ℝ ∞ f.symm f.target)
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target) :
    ContDiffOn ℝ ∞ (f.trans g) (f.trans g).source ∧
      ContDiffOn ℝ ∞ (f.trans g).symm (f.trans g).target := by
  constructor
  · rw [OpenPartialHomeomorph.coe_trans,OpenPartialHomeomorph.trans_source]
    exact hg.comp (hf.mono inter_subset_left) (fun _ hx=>hx.2)
  · rw [OpenPartialHomeomorph.coe_trans_symm,OpenPartialHomeomorph.trans_target]
    exact hf'.comp (hg'.mono inter_subset_left) (fun _ hx=>hx.2)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (DarbouxModel n×ℝ) M]
local notation "D" => (DarbouxModel n)
local notation "E" => (D×ℝ)

/-- A true centered open partial diffeomorphism from the standard
model to the original coordinates, pulling back the actual original
defining one-form to the literal book expression. -/
theorem exists_actual_model_contact_darboux
    {Hc : ContactStructure (DarbouxModel n×ℝ) M} {p : M}
    {A : ActualOriginalContactReebChart Hc p} {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P) :
    ∃ e : OpenPartialHomeomorph E E,
      0∈e.source ∧ e 0=chartAt E p p ∧ e.target⊆A.modelDomain ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x∈e.source,∀ v : E,
        A.definingForm.inChart p (e x) ![fderiv ℝ e x v]=v.2+∑ i : Fin n,x.1.1 i*v.1.2 i := by
  let K := ActualReebPlaque A
  obtain ⟨d,hd,hR⟩ := actual_reeb_flowbox_contains_original_rectangle Q
  obtain ⟨L,hB₀,hExt,hB,hNd⟩ := exists_actual_contact_plaque_center_standard Q hd hR
  let a := actualStandardContactPlaqueOne n
  let b := actualNormalizedContactPlaqueOne P L
  let U : Set D := L.symm ⁻¹' ball 0 d
  have hU : IsOpen U := isOpen_ball.preimage L.symm.continuous
  have hU₀ : (0:D)∈U := by
    change L.symm 0∈ball 0 d
    rw [map_zero]
    exact mem_ball_self hd
  obtain ⟨e,he₀,he0,heF,heI,heβ⟩ := exists_actual_strict_local_contact_comparison a b hU hU₀
    (actual_standard_contact_plaque_one_smooth n).contDiffOn hB
    (actual_standard_contact_plaque_one_origin n) hB₀ hExt.symm hNd
  let T : E≃L[ℝ](K×ℝ) := L.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let G : OpenPartialHomeomorph E (K×ℝ) := T.toHomeomorph.toOpenPartialHomeomorph
  let R : Set (K×ℝ) := ball 0 d×ˢIoo (-d) d
  let Qr := Q.chart.restrOpen R (isOpen_ball.prod isOpen_Ioo)
  have hQrS : Qr.source=Q.chart.source∩R := Q.chart.restrOpen_source _ _
  have hQrT : Qr.target⊆Q.chart.target := by
    intro y hy
    have hyS : Qr.symm y∈Q.chart.source := (hQrS ▸ Qr.map_target hy).1
    have hRight : Q.chart (Qr.symm y)=y := Qr.right_inv hy
    rw [←hRight]
    exact Q.chart.map_source hyS
  have hQs : ContDiffOn ℝ ∞ Qr Qr.source := by
    change ContDiffOn ℝ ∞ Q.chart Qr.source
    exact Q.forward_smooth.mono (fun _ hx=>(hQrS ▸ hx).1)
  have hQi : ContDiffOn ℝ ∞ Qr.symm Qr.target := by
    change ContDiffOn ℝ ∞ Q.chart.symm Qr.target
    exact Q.inverse_smooth.mono hQrT
  have hGf : ContDiffOn ℝ ∞ G G.source := T.contDiff.contDiffOn
  have hGi : ContDiffOn ℝ ∞ G.symm G.target := T.symm.contDiff.contDiffOn
  let g := G.trans Qr
  obtain ⟨hgf,hgi⟩ := model_partial_trans_contDiff G Qr hGf hGi hQs hQi
  let z := e.trans g
  obtain ⟨hzf,hzi⟩ := model_partial_trans_contDiff e g heF heI hgf hgi
  have hR₀ : (0:K×ℝ)∈R := ⟨mem_ball_self hd,⟨neg_lt_zero.mpr hd,hd⟩⟩
  have hQr₀ : (0:K×ℝ)∈Qr.source := hQrS.symm ▸ ⟨Q.source_center,hR₀⟩
  have hT0 : G 0=0 := map_zero T
  have hG₀ : (0:E)∈G.source := mem_univ _
  have hg₀ : (0:E)∈g.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hG₀,?_⟩
    change G 0∈Qr.source
    rw [hT0]
    exact hQr₀
  have hz₀ : (0:E)∈z.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨he₀,?_⟩
    change e 0∈g.source
    rw [he0]
    exact hg₀
  have hz0 : z 0=chartAt E p p := by
    change Qr (G (e 0))=_
    rw [he0,hT0]
    exact Q.center_value
  have hzt : z.target⊆A.modelDomain := by
    intro y hy
    have h : y∈g.target := ((e.trans_target g) ▸ hy).1
    exact Q.target_actual (hQrT (((G.trans_target Qr) ▸ h).1))
  refine ⟨z,hz₀,hz0,hzt,hzf,hzi,?_⟩
  intro x hx v
  have hx' := (e.trans_source g) ▸ hx
  have heX : e x∈g.source := hx'.2
  have hy : G (e x)∈Qr.source := ((G.trans_source Qr) ▸ heX).2
  have hrect : G (e x)∈R := (hQrS ▸ hy).2
  let w := fderiv ℝ e x v
  have hE := (heF.contDiffAt (e.open_source.mem_nhds hx'.1)).differentiableAt (by simp)
  have hQ := (hQs.contDiffAt (Qr.open_source.mem_nhds hy)).differentiableAt (by simp)
  have hdE : fderiv ℝ z x v=fderiv ℝ Qr (T (e x)) (T w) := by
    have hG : HasFDerivAt (G : E→K×ℝ) (T : E→L[ℝ](K×ℝ)) (e x) :=
      T.toContinuousLinearMap.hasFDerivAt
    have hD := (hQ.hasFDerivAt.comp x (hG.comp x hE.hasFDerivAt)).fderiv
    exact congrArg (fun J : E→L[ℝ]E=>J v) hD
  rw [hdE]
  have hPf := actual_reeb_pfaff_product_on_rectangle Q hd hR (T (e x)) hrect (T w)
  have hrw : (fun i : Fin 1=> fderiv ℝ Qr (T (e x)) (![T w] i)) =
      ![fderiv ℝ Qr (T (e x)) (T w)] := by funext i; fin_cases i; rfl
  have hQeq : (Qr : K×ℝ→E)=actualModelReebPlaqueFlow P := Q.forward_eq
  unfold actualReebFlowboxPfaff at hPf
  change (A.definingForm.inChart p (actualModelReebPlaqueFlow P (T (e x))))
    (fun i=> fderiv ℝ (actualModelReebPlaqueFlow P) (T (e x)) (![T w] i))=_
    at hPf
  rw [←hQeq,hrw] at hPf
  change (A.definingForm.inChart p (z x)) ![fderiv ℝ Qr (T (e x)) (T w)]=
      actualReebPlaqueOne P (L.symm (e x).1) ![L.symm w.1]+w.2 at hPf
  have hbEval : b (e x).1 ![w.1]=actualReebPlaqueOne P (L.symm (e x).1) ![L.symm w.1] := by
    change actualReebPlaqueOne P (L.symm (e x).1) (fun i=>L.symm (![w.1] i))=_
    congr 1
    funext i
    fin_cases i
    rfl
  rw [←hbEval,heβ x hx'.1 v,actual_standard_contact_plaque_one_eval] at hPf
  rw [add_comm]
  exact hPf

#print axioms exists_actual_model_contact_darboux
end CannasHarness.Smooth.Ch10ActualModelContactDarboux


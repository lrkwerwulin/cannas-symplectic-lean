import CannasHarness.Chapter18ActualOpenClockCompatibility
import CannasHarness.Chapter18ActualCompactLiouvilleBranchWindow
import CannasHarness.Chapter18ActualCompactBandCorrectedCanonicalTorus

/-! The compact-leaf case of the original action-angle conclusion is
local to the selected compact connected original regular leaf. No
properness of the original map, compactness of its other components,
or completeness of its fields off the documented neighbourhood is
assumed. This is not the unrestricted printed 18.12(b). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))
local notation "T" => (NativePeriodTorusProduct n n)
local notation "IT" => (nativePeriodTorusModel n n)
local notation "K" => ((Fin n→ℝ) × CircleProductModel (Fin n))
local notation "IK" => 𝓘(ℝ,((Fin n→ℝ) × CircleProductModel (Fin n)))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

omit [T2Space M] in
private theorem actualOpenRestriction_isolated_central_connected {c : Y}
    (p : H.level c) (W : Opens M) (x₀ : W)
    (hW : (W : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y)=H.actualOriginalLiouvilleLeaf p)
    (q : (H.actualOpenRestriction W x₀).level c) :
    connectedComponent q=univ := by
  let Z := (H.actualOpenRestriction W x₀).level c
  let j : Z→M := (Subtype.val : W→M) ∘ Subtype.val
  have hj : IsInducing j := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hImage : j '' (univ:Set Z)=H.actualOriginalLiouvilleLeaf p := by
    rw [←hW]
    ext x
    constructor
    · rintro ⟨r,_,rfl⟩
      exact ⟨r.val.property,Set.mem_singleton_iff.mpr r.property⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨⟨x,hx⟩,Set.mem_singleton_iff.mp hc⟩,mem_univ _,rfl⟩
  have hK : IsPreconnected (H.actualOriginalLiouvilleLeaf p) :=
    isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hZ : IsPreconnected (univ:Set Z) := hj.isPreconnected_image.mp (by rw [hImage]; exact hK)
  exact Subset.antisymm (subset_univ _) (hZ.subset_connectedComponent (mem_univ q))

/-- A true native standard torus chart around the selected original
compact regular leaf, with the original Hamiltonian clocks on its real
cover, the original integral map as base before the action change,
and the canonical form of the original ambient symplectic tensor. -/
theorem actual_single_compact_regular_leaf_canonical_action_angle {c : Y}
    (p : H.level c) (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hK : IsCompact (connectedComponent p)) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∃ ε > (0:ℝ), ∃ v : Y→Fin n→Y, ∃ γ : Y→Y, ∃ σ : Y→M,
      ContDiffOn ℝ ∞ γ (Metric.ball c ε) ∧ γ c=0 ∧
      ContMDiffOn IY IM ∞ σ (Metric.ball c ε) ∧ σ c=p.val ∧
      (∀ b∈Metric.ball c ε, actualJointIntegralMap H.f (σ b)=b) ∧
      (∃ a : PartialDiffeomorph IY IY Y Y ∞,
        Metric.ball c ε⊆a.source ∧ a.toFun=normalizedActualAction v c) ∧
      ∃ e : PartialDiffeomorph IT IM T M ∞,
        e.source=Prod.fst⁻¹' Metric.ball c ε ∧
        e.target ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y)=H.actualOriginalLiouvilleLeaf p ∧
        e.target⊆H.actualOriginalRegularLocus ∧
        (∀ x∈e.target, ∀ i : Fin n, H.domain i x=univ) ∧
        (∀ z ∈ e.source, actualJointIntegralMap H.f (e z)=z.1) ∧
        (∀ z : Y×Y, z.1∈Metric.ball c ε →
          e (actualStandardPeriodPhaseCover z)=
            H.actualAmbientJointEndpoint (periodFrameCLM (v z.1) (z.2+γ z.1)) (σ z.1)) ∧
        ∀ z : Y×Y, z.1∈Metric.ball c ε →
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from
            Form.pullback (E := Y×Y) (F := K) actualStandardPeriodPhaseCover
              (Form.pullback (E := K) (F := E) e H.form.form) z)=
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
              (actualBaseActionCoordinateCLM (normalizedActualAction v c) z.1 i) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  let f := actualJointIntegralMap H.f
  have hf := actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)
  obtain ⟨O,_,hOR,δ,hδ,_,hKW,hWc,_,hComp⟩ :=
    H.actualCompactLiouvilleLeaf_isolatedRegularWindow p hdim hReg hK
  let C : Opens Y := ⟨Metric.ball c δ,Metric.isOpen_ball⟩
  let W : Opens M := ⟨(O:Set M) ∩ f ⁻¹' (C:Set Y),O.isOpen.inter (C.isOpen.preimage hf.continuous)⟩
  let w₀ : W := ⟨p.val,hKW ⟨p,mem_connectedComponent,rfl⟩⟩
  let Hₒ := H.actualOpenRestriction W w₀
  let fₒ := actualJointIntegralMap Hₒ.f
  have hfₒ := actualJointIntegralMap_smooth Hₒ.f (fun i => (Hₒ.hamiltonian i).1)
  let pₒ : Hₒ.level c := ⟨w₀,p.property⟩
  have hCompₒ (b : Y) (hb : b∈C) : CompactSpace (Hₒ.level b) := hComp b hb
  have hWReg (x : W) : x.val ∈ H.actualOriginalRegularLocus := hOR (subset_closure x.property.1)
  have hRegₒ (b : Y) (_hb : b∈C) (q : Hₒ.level b) : Surjective (mfderiv IM IY fₒ q.val) := by
    let D1 : E→L[ℝ]Y := mfderiv IM IY fₒ q.val
    let D2 : E→L[ℝ]Y := mfderiv IM IY f q.val.val
    have hD : D1=D2 := H.actualOpenRestriction_mfderiv_integralMap_eq W w₀ q.val
    have h2 : Surjective D2 := hWReg q.val
    change Surjective D1
    exact hD.symm ▸ h2
  have hc : c∈C := Metric.mem_ball_self hδ
  have hd : Module.finrank ℝ E=Module.finrank ℝ Y+Module.finrank ℝ Y := by simp [hdim,two_mul]
  let Dₒ := actualJointRegularAtlas (Q:=Y) fₒ c hfₒ (hRegₒ c hc) hd
  have hcC : connectedComponent pₒ=univ :=
    H.actualOpenRestriction_isolated_central_connected p W w₀ hWc pₒ
  obtain ⟨ε,hε,hUC,hUS,v,γ,hγ,hγc,ha,e₀,heS,heT,heF,hTensor⟩ :=
    Hₒ.actual_compact_regular_band_canonical_torus_action_angle Dₒ pₒ C hc hCompₒ hdim hRegₒ
  let U := Metric.ball c ε
  let σₒ : Y→W := Dₒ.actualNearbyLevelSection pₒ
  let σ : Y→M := (Subtype.val : W→M) ∘ σₒ
  have hσ := Dₒ.actualNearbyLevelSection_smooth_section pₒ
  have hσC := Dₒ.actualNearbyLevelSection_at_center pₒ
  let j := actualOpenInclusion_nativePartialDiffeomorph (E:=E) W w₀
  let e := e₀.trans j
  have hS : e.source=Prod.fst⁻¹' U := by
    change e₀.source ∩ (e₀ : T→W) ⁻¹' (univ:Set W)=_
    rw [Set.preimage_univ,Set.inter_univ,heS]
  have hT : e.target=(Subtype.val : W→M) '' e₀.target := by
    ext x
    change (x∈j.target ∧ j.invFun x∈e₀.target) ↔ x∈(Subtype.val : W→M) '' e₀.target
    constructor
    · rintro ⟨hx,hj⟩
      exact ⟨j.invFun x,hj,j.right_inv hx⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.property,?_⟩
      change j.invFun (j q) ∈ e₀.target
      have hj : j.invFun (j q)=q := j.left_inv (show q∈(univ:Set W) from mem_univ _)
      exact hj.symm ▸ hq
  have hcc : c∈U := Metric.mem_ball_self hε
  have hCen : e.target ∩ f ⁻¹' ({c}:Set Y)=H.actualOriginalLiouvilleLeaf p := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxc⟩
      rw [←hWc]
      rcases hT ▸ hx with ⟨q,_,rfl⟩
      exact ⟨q.property,hxc⟩
    · intro x hx
      have hh : x∈(W:Set M) ∩ f ⁻¹' ({c}:Set Y) := hWc.symm ▸ hx
      let qₒ : Hₒ.level c := ⟨⟨x,hh.1⟩,Set.mem_singleton_iff.mp hh.2⟩
      refine ⟨?_,hh.2⟩
      rw [hT,heT]
      refine ⟨qₒ.val,⟨c,hcc,pₒ,qₒ,hσC.2.symm,rfl,?_⟩,rfl⟩
      rw [hcC]
      exact mem_univ _
  have hRegE : e.target⊆H.actualOriginalRegularLocus := by
    rw [hT]
    rintro _ ⟨q,_,rfl⟩
    exact hWReg q
  have hComplete (x : M) (hx : x∈e.target) (i : Fin n) : H.domain i x=univ := by
    rw [hT,heT] at hx
    rcases hx with ⟨q,⟨b,hb,_,r,_,hr,_⟩,rfl⟩
    letI := hCompₒ b (hUC hb)
    have hB : Hₒ.CompleteOnLevel b := Hₒ.compact_whole_level_original_complete
    rw [←hr]
    exact (H.actualOpenRestriction_clocks_agree_at_complete_level W w₀ hB i r).1
  have hIntE (z : T) (hz : z∈e.source) : f (e z)=z.1 := by
    obtain ⟨r,hr⟩ := actualStandardPeriodPhaseCover_surjective z
    have hFst : r.1=z.1 := (actualStandardPeriodPhaseCover_fst r).symm.trans (congrArg Prod.fst hr)
    have hzb : z∈Prod.fst ⁻¹' U := hS ▸ hz
    have hb : r.1∈U := by rw [hFst]; exact hzb
    rw [←hFst,←hr]
    change fₒ (e₀ (actualStandardPeriodPhaseCover r))=r.1
    rw [heF r hb]
    change fₒ (Hₒ.actualBaseTimeEndpoint Dₒ pₒ (actualPeriodFrameSubstitution v
        (actualBaseTimeShift γ r)))=r.1
    exact (Hₒ.actualBaseTimeEndpoint_smooth_integral_law Dₒ pₒ C hCompₒ).2.2
      (show actualPeriodFrameSubstitution v (actualBaseTimeShift γ r)∈Hₒ.actualBaseTimeDomain Dₒ pₒ C
        from ⟨hUS hb,hUC hb⟩)
  have hClockE (z : Y×Y) (hz : z.1∈U) :
      e (actualStandardPeriodPhaseCover z)=
        H.actualAmbientJointEndpoint (periodFrameCLM (v z.1) (z.2+γ z.1)) (σ z.1) := by
    let qₒ : Hₒ.level z.1 := ⟨σₒ z.1,hσ.2 z.1 (hUS hz)⟩
    letI := hCompₒ z.1 (hUC hz)
    change (e₀ (actualStandardPeriodPhaseCover z)).val=_
    rw [heF z hz]
    exact H.actualOpenRestriction_jointEndpoint_agrees W w₀ Hₒ.compact_whole_level_original_complete
      qₒ (periodFrameCLM (v z.1) (z.2+γ z.1))
  have hjS : ContMDiff IM IM ∞ (Subtype.val : W→M) := contMDiff_subtype_val
  refine ⟨ε,hε,v,γ,σ,hγ,hγc,hjS.comp_contMDiffOn (hσ.1.mono hUS),congrArg (Subtype.val : W→M) hσC.2,
    fun b hb => hσ.2 b (hUS hb),ha,e,hS,hCen,hRegE,hComplete,hIntE,hClockE,?_⟩
  intro z hz
  let P : Y×Y→T := actualStandardPeriodPhaseCover
  have hzP : P z∈e₀.source := by rw [heS]; exact hz
  have hMod : IK=IT := modelWithCornersSelf_prod
  have heD : MDifferentiableAt IK IM (e₀ : T→W) (P z) := by
    rw [hMod]
    exact e₀.mdifferentiableAt (by simp) hzP
  have hjD : MDifferentiableAt IM IM (Subtype.val : W→M) (e₀ (P z)) :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hInner :
      Form.pullback (E:=K) (F:=E) (e : T→M) H.form.form (P z)=
        Form.pullback (E:=K) (F:=E) (e₀ : T→W) Hₒ.form.form (P z) :=
    actualCompactPeriod_pullback_chain_at (e₀ : T→W) (Subtype.val : W→M) H.form.form (P z) heD hjD
  have hOuter :
      Form.pullback (E:=Y×Y) (F:=K) P (Form.pullback (E:=K) (F:=E) (e : T→M) H.form.form) z =
        Form.pullback (E:=Y×Y) (F:=K) P (Form.pullback (E:=K) (F:=E) (e₀ : T→W) Hₒ.form.form) z := by
    change (Form.pullback (E:=K) (F:=E) (e : T→M) H.form.form (P z)).compContinuousLinearMap _ =
      (Form.pullback (E:=K) (F:=E) (e₀ : T→W) Hₒ.form.form (P z)).compContinuousLinearMap _
    rw [hInner]
  exact hOuter.trans (hTensor z hz)

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actual_single_compact_regular_leaf_canonical_action_angle
end CannasHarness.Smooth.Ch18JointRegular

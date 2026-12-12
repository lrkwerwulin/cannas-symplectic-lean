import CannasHarness.Chapter10ActualContactPfaffProduct
import CannasHarness.Chapter07ActualFamilyNondegenerateCollar

/-! The actual time-zero Pfaff plaque is a genuinely symplectic
transverse model after taking its exterior differential. At the
centre it is the original restricted contact exterior tensor, not
an assumed symplectic slice, and the original one-form vanishes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
noncomputable section
open Set Filter Function Topology Metric Manifold ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualContactPlaqueSymplectic
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow Ch10ActualContactReebFlowbox
open Ch10ActualFlowboxExteriorData Ch10ActualContactPfaffProduct
open Ch10GrayNativeContactCoordinates Ch10GrayRankOneSolver
open Ch07ActualFamilyNondegenerateCollar Ch30ActualCircleCoupling
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
/-- The spatial plaque is exactly the affine inclusion at time zero;
its pulled-back tensor is the original tensor restricted along that
actual inclusion, with the true derivative. -/
theorem actual_reeb_plaque_one_affine
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    (P : ActualContactReebFlowGerm A) (x : ActualReebPlaque A) :
    actualReebPlaqueOne P x =
      (A.definingForm.inChart p (chartAt E p p+(x:E))).compContinuousLinearMap
        (ActualReebPlaque A).subtypeL := by
  let K := ActualReebPlaque A
  let c := chartAt E p p
  let F : K×ℝ→E := actualModelReebPlaqueFlow P
  let j : K→K×ℝ := fun y=>(y,0)
  let D : (K×ℝ)→L[ℝ]E := fderiv ℝ F (x,0)
  let I := ContinuousLinearMap.inl ℝ K ℝ
  have hj : HasFDerivAt j I x := hasFDerivAt_prodMk_left x (0:ℝ)
  have hF : HasFDerivAt F D (j x) :=
    ((actual_model_reeb_plaque_flow_smooth P).differentiable (by simp) (j x)).hasFDerivAt
  have hA : F ∘ j=(fun y : K=>c+(y:E)) := by
    funext y
    exact P.flow.zero (c+(y:E))
  have hJ := hF.comp x hj
  rw [hA] at hJ
  have hAff : HasFDerivAt (fun y : K=>c+(y:E)) K.subtypeL x :=
    (K.subtypeL.hasFDerivAt (x:=x)).const_add c
  have hL := hJ.fderiv.symm.trans hAff.fderiv
  have hPoint : F (x,0)=c+(x:E) := congrFun hA x
  apply ContinuousAlternatingMap.ext
  intro v
  change A.definingForm.inChart p (F (x,0)) (fun i=>D (I (v i)))=
    A.definingForm.inChart p (c+(x:E)) (fun i=>K.subtypeL (v i))
  rw [hPoint]
  apply congrArg (A.definingForm.inChart p (c+(x:E)))
  funext i
  exact congrArg (fun L : K→L[ℝ]E=>L (v i)) hL

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_plaque_origin_zero
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    (P : ActualContactReebFlowGerm A) : actualReebPlaqueOne P 0=0 := by
  rw [actual_reeb_plaque_one_affine]
  apply ContinuousAlternatingMap.ext
  intro v
  let c := chartAt E p p
  have h₀ : ((v 0:E) : E)∈(chartCovector A.definingForm p c).ker := (v 0).2
  have h : chartCovector A.definingForm p c (v 0:E)=0 := h₀
  have hv : (fun i : Fin 1=>(v i:E))=![((v 0):E)] := by
    funext i
    fin_cases i
    rfl
  change A.definingForm.inChart p (c+((0:ActualReebPlaque A):E))
    (fun i=>(v i:E))=0
  rw [Submodule.coe_zero,add_zero,hv,←unbundleOne_apply]
  exact h

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_plaque_origin_exterior
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    (P : ActualContactReebFlowGerm A) :
    extDeriv (actualReebPlaqueOne P) 0 =
      (extDeriv (A.definingForm.inChart p) (chartAt E p p)).compContinuousLinearMap
        (ActualReebPlaque A).subtypeL := by
  let K := ActualReebPlaque A
  let c := chartAt E p p
  let g : K→E := fun x=>c+(x:E)
  let α := A.definingForm.inChart p
  have hg : ContDiff ℝ 2 g := contDiff_const.add K.subtypeL.contDiff
  have hg₀ : g 0=c := by simp [g]
  have hD : ∀x,fderiv ℝ g x=K.subtypeL :=
    fun x=>((K.subtypeL.hasFDerivAt (x:=x)).const_add c).fderiv
  have hα : DifferentiableAt ℝ α (g 0) := by
    rw [hg₀]
    exact (((A.defining.1 p).mono A.model_in_domain).contDiffAt
      (A.model_open.mem_nhds A.model_center_mem)).differentiableAt (by simp)
  have hE := extDeriv_pullback hα hg.contDiffAt (by simp)
  have he : (fun x=> (α (g x)).compContinuousLinearMap (fderiv ℝ g x))=actualReebPlaqueOne P := by
    funext x
    rw [hD x]
    exact (actual_reeb_plaque_one_affine P x).symm
  rw [he,hg₀,hD] at hE
  exact hE

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_plaque_origin_nondegenerate
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    (P : ActualContactReebFlowGerm A) :
    actualNativeLeftNondegenerate (extDeriv (actualReebPlaqueOne P) 0) := by
  let c := chartAt E p p
  let K := ActualReebPlaque A
  let α := A.definingForm.inChart p
  let a := chartCovector A.definingForm p
  let b := dCoordinate a
  have hr := A.model_regular c A.model_center_mem
  have haC := (((A.defining.1 p).mono A.model_in_domain).contDiffAt
    (A.model_open.mem_nhds A.model_center_mem)).differentiableAt (by simp)
  intro u hu
  apply Subtype.ext
  change (u:E)=0
  have hzu : a c (u:E)=0 := u.2
  apply hr.kernel_nondegenerate (u:E) hzu
  intro v hv
  let vK : K := ⟨v,hv⟩
  have hh := hu vK
  rw [actual_reeb_plaque_origin_exterior P] at hh
  have hEval : (extDeriv α c) ![(u:E),v]=0 := by
    change (extDeriv α c) (fun i:Fin 2=>(![u,vK] i:E))=0 at hh
    have he : (fun i:Fin 2=>(![u,vK] i:E))=![(u:E),v] := by
      funext i
      fin_cases i <;> rfl
    rwa [he] at hh
  change dCoordinate (fun x=>unbundleOne (α x)) c (u:E) v=0
  exact (dCoordinate_unbundleOne_eq_extDeriv α haC (u:E) v).trans hEval

private theorem local_exterior_one_smooth {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (hU : IsOpen U)
    {β : V→V [⋀^Fin 1]→L[ℝ]ℝ} (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (extDeriv β) U := by
  letI : NormedAddCommGroup (V→L[ℝ](V [⋀^Fin 1]→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (V→L[ℝ](V [⋀^Fin 1]→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedSpace
  have hJ := hβ.fderivWithin hU.uniqueDiffOn (by rw [ENat.coe_top_add_one])
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ β) U :=
    hJ.congr (fun x hx=>(fderivWithin_of_mem_nhds (hU.mem_nhds hx)).symm)
  exact (alternatizeUncurryFinCLM ℝ V ℝ (n:=1)).contDiff.comp_contDiffOn hD

theorem actual_reeb_plaque_symplectic_at_nearby_points
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
    {d : ℝ} (hd : 0<d)
    (hR : ball (0:ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source) :
    ∃ r>(0:ℝ),r≤d ∧
      ContDiffOn ℝ ∞ (extDeriv (actualReebPlaqueOne P)) (ball 0 r) ∧
      ∀x∈ball (0:ActualReebPlaque A) r,
        actualNativeLeftNondegenerate (extDeriv (actualReebPlaqueOne P) x) ∧
        extDeriv (extDeriv (actualReebPlaqueOne P)) x=0 := by
  let K := ActualReebPlaque A
  let β := actualReebPlaqueOne P
  let U : Set K := ball 0 d
  let B := extDeriv β
  have hβ : ContDiffOn ℝ ∞ β U := actual_reeb_plaque_one_smooth Q hd hR
  have hB : ContDiffOn ℝ ∞ B U := local_exterior_one_smooth isOpen_ball hβ
  let S : Set (K [⋀^Fin 2]→L[ℝ]ℝ) := {a | actualNativeLeftNondegenerate a}
  have hV : IsOpen (U∩B ⁻¹' S) :=
    hB.continuousOn.isOpen_inter_preimage isOpen_ball family_form_left_nondegenerate_open
  have h0 : (0:K)∈U∩B ⁻¹' S := ⟨mem_ball_self hd,actual_reeb_plaque_origin_nondegenerate P⟩
  obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.mp hV 0 h0
  let ε := min r d
  have hε : 0<ε := lt_min hr hd
  have hC : ball (0:K) ε⊆U∩B ⁻¹' S :=
    (ball_subset_ball (min_le_left _ _)).trans hSub
  refine ⟨ε,hε,min_le_right _ _,hB.mono (hC.trans inter_subset_left),?_⟩
  intro x hx
  have hxU := hC hx
  refine ⟨hxU.2,extDeriv_extDeriv_apply (hβ.contDiffAt (isOpen_ball.mem_nhds hxU.1)) ?_⟩
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

theorem actual_reeb_plaque_dimension {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel n×ℝ) X] {H : ContactStructure (DarbouxModel n×ℝ) X} {p : X}
    (A : ActualOriginalContactReebChart H p) :
    Module.finrank ℝ (ActualReebPlaque A)=Module.finrank ℝ (DarbouxModel n) := by
  let c := chartAt (DarbouxModel n×ℝ) p p
  let a := chartCovector A.definingForm p c
  let r := A.reebField c
  have hn : a r=1 := (unbundleOne_apply (A.definingForm.inChart p c) r).trans
    (A.reeb_normalization c A.model_center_mem)
  have he := (modelReebTransverseEquiv a r hn).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (ActualReebPlaque A×ℝ)=Module.finrank ℝ (DarbouxModel n×ℝ) at he
  simp only [Module.finrank_prod] at he
  have hD := Nat.add_right_cancel he
  simpa only [Module.finrank_prod] using hD

#print axioms actual_reeb_plaque_one_affine
#print axioms actual_reeb_plaque_origin_zero
#print axioms actual_reeb_plaque_origin_exterior
#print axioms actual_reeb_plaque_origin_nondegenerate
#print axioms actual_reeb_plaque_symplectic_at_nearby_points
#print axioms actual_reeb_plaque_dimension
end CannasHarness.Smooth.Ch10ActualContactPlaqueSymplectic


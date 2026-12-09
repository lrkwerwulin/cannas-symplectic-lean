import CannasHarness.CodexAIGCUnnumbered29KernelAmbientSmooth
import CannasHarness.CodexAIGCUnnumbered29GlobalForm
import CannasHarness.CodexAIGCUnnumbered29TorusSplitting

/-! # Delzant descent identity on the entire actual zero level
Cannas da Silva, physical PDF 189:b008. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 1500000
noncomputable section
namespace CannasHarness.Delzant
open Set Filter Topology ChartedSpace CannasHarness.Smooth
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Z" => zeroLevel v bounds
local notation "Q" => ch29KernelOrbitQuotient v bounds
local notation "T" => (Fin (d-n) → Circle)
local notation "X" => Ch29LevelModel n d
local notation "Y" => (Fin n → ℂ)
local notation "E₀" => (Fin d → ℂ)
local notation "IZ" => 𝓘(ℝ,X)
local notation "IQ" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E₀)
local notation "IT" => 𝓘(ℝ,ch29TorusModel (d-n))
local notation "q" => Quotient.mk (ch29KernelOrbitSetoid v bounds)
local notation "iZ" => (fun z : Z ↦ z.1)
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

section Formula
variable (a : Ch29LevelChartData v bounds)
local notation "c" => a.vertex
local notation "P" => ch29LevelPartialHomeomorph a
local notation "B" => ch29VertexPartialHomeomorph c
local notation "W" => ch29SliceCoordinateDomain v bounds (c).face (c).basis (c).basis_spec
local notation "F" => ch29FillSlice v bounds (c).face (c).basis (c).basis_spec
local notation "e" => ch29LevelComplementEquiv (c).face

private theorem target_retained (x : X) (hx : x ∈ (P).target) : x.1 ∈ W := by
  unfold ch29LevelPartialHomeomorph at hx
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target] at hx
  have h := hx.1.1
  rw [ch29LevelRetainedInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at h
  exact h

private def phaseWrite (x : X) : T :=
  fun j ↦ (stereographic' 1 (a.pole j)).symm (x.2 j)

private def chartGauge (x : X) : Fin d → Circle :=
  ((ch29KernelTorusParam c (phaseWrite a x)).1)⁻¹

private theorem phaseWrite_smooth :
    letI := ch29TorusChartedSpace (d-n)
    ContMDiff IZ IT ∞ (phaseWrite a) := by
  letI := ch29TorusChartedSpace (d-n)
  let s := ch29LevelPhaseChart a.pole
  have hT : s.target = univ := by
    change {t | ∀ j ∈ (univ : Set (Fin (d-n))), t j ∈ (stereographic' 1 (a.pole j)).target} = univ
    simp
  have hsA : s ∈ atlas (ch29TorusModel (d-n)) T := by
    change ∃ b : Fin (d-n) → OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)),
      b ∈ _ ∧ OpenPartialHomeomorph.pi b = s
    refine ⟨fun j ↦ stereographic' 1 (a.pole j), ?_, rfl⟩
    intro j _
    exact ⟨a.pole j,rfl⟩
  letI := ch29TorusIsManifold (d-n)
  have hs : ContMDiff IT IT ∞ s.symm := by
    intro t
    exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hsA) (hT ▸ mem_univ t)
  have hpr : ContMDiff IZ IT ∞ (fun x : X ↦ x.2) := contDiff_snd.contMDiff
  exact hs.comp hpr

private theorem chartGauge_differentiable (x : X) (j : Fin d) :
    DifferentiableAt ℝ (fun w ↦ (chartGauge a w j : ℂ)) x := by
  letI := ch29TorusChartedSpace (d-n)
  have h := (ch29KernelTorusParam_contMDiff_toComplex c).comp (phaseWrite_smooth a)
  have hcoord := (contMDiff_pi_space.mp h j x).contDiffAt.differentiableAt (by simp)
  exact hcoord.inv (Circle.coe_ne_zero _)

private theorem chartGauge_mem (x : X) : torusProjection v (chartGauge a x) = 1 := by
  let L := ch29TorusProjectionHom v
  change L (((ch29KernelTorusParam c (phaseWrite a x)).1)⁻¹) = 1
  rw [map_inv, show L (ch29KernelTorusParam c (phaseWrite a x)).1 = 1 from
    (ch29KernelTorusParam c (phaseWrite a x)).2, inv_one]

private theorem chart_inverse_ambient (x : X) (hx : x ∈ (P).target) :
    ((P).symm x).1 = diagonalAction (chartGauge a x) (F x.1) := by
  have hw := target_retained a x hx
  have he : (ch29LevelRetainedInclusion c).symm x.1 = ⟨x.1,hw⟩ := by
    apply Subtype.ext
    apply (ch29LevelRetainedInclusion c).right_inv
    rw [ch29LevelRetainedInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hw
  have hp : (ch29LevelPhaseChart a.pole).symm x.2 = phaseWrite a x := rfl
  conv_lhs =>
    rw [ch29LevelPartialHomeomorph]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_symm_apply,
    OpenPartialHomeomorph.symm_symm, he, hp]
  rfl

/-- The ambient form in a full level chart, including the phase directions,
equals the standard form on the retained factors pulled back by fst. -/
theorem ch29LevelInverseChart_ambientForm (x : X) (hx : x ∈ (P).target) :
    (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
      (fderiv ℝ (iZ ∘ (P).symm) x) =
    (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ Y (ch29TorusModel (d-n))) := by
  let f : X → E₀ := F ∘ Prod.fst
  let m : X → (Fin n → ℝ) := ch29SliceMomentPoint v bounds (c).face (c).basis (c).basis_spec ∘ Prod.fst
  let u := chartGauge a
  have hw := target_retained a x hx
  have hf₀ := ((ch29FillSlice_smoothOn_and_pullback v bounds (c).face (c).basis (c).basis_spec).1 _ hw).contDiffAt
    ((ch29SliceCoordinateDomain_isOpen v bounds (c).face (c).basis (c).basis_spec).mem_nhds hw)
  have hfst : DifferentiableAt ℝ (fun x : X ↦ x.1) x :=
    (ContinuousLinearMap.fst ℝ Y (ch29TorusModel (d-n))).differentiableAt
  have hf : DifferentiableAt ℝ f x := (hf₀.differentiableAt (by simp)).comp x hfst
  have hm₀ : ContDiffAt ℝ ∞ (ch29SliceMomentPoint v bounds (c).face (c).basis (c).basis_spec) x.1 :=
    (ch29SliceMomentPoint_smooth v bounds (c).face (c).basis (c).basis_spec).contDiffAt
  have hm : DifferentiableAt ℝ m x :=
    (hm₀.differentiableAt (by simp)).comp x hfst
  have hfactor : ambientMoment bounds ∘ f =ᶠ[𝓝 x] dualProjection v ∘ m := by
    filter_upwards [(P).open_target.mem_nhds hx] with y hy
    exact ch29FillSlice_ambientMoment v bounds (c).face (c).basis (c).basis_spec y.1
      (target_retained a y hy)
  have hg := ch29KernelPhase_stdForm_pullback_of_factorization v bounds u f m x
    (chartGauge_differentiable a x) hf hm
    (Filter.Eventually.of_forall (chartGauge_mem a)) hfactor
  have hEq : (iZ ∘ (P).symm) =ᶠ[𝓝 x] (fun y ↦ diagonalAction (u y) (f y)) := by
    filter_upwards [(P).open_target.mem_nhds hx] with y hy
    exact chart_inverse_ambient a y hy
  rw [hEq.fderiv_eq, hg]
  have hd : fderiv ℝ f x = (fderiv ℝ F x.1).comp
      (ContinuousLinearMap.fst ℝ Y (ch29TorusModel (d-n))) := by
    exact fderiv_comp x (hf₀.differentiableAt (by simp)) hfst |>.trans (by
      rw [fderiv_fst])
  rw [hd]
  change ((delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
      (fderiv ℝ F x.1)).compContinuousLinearMap _ = _
  rw [(ch29FillSlice_smoothOn_and_pullback v bounds (c).face (c).basis (c).basis_spec).2 _ hw]

end Formula
#print axioms ch29LevelInverseChart_ambientForm

/-- The actual reduction equation (q^*ω_Δ=i^*ω_0) on the entire
literal zero level, including all tangent phase directions. -/
theorem ch29WholeLevel_pullback_eq
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    Form.pullback (E := X) (F := Y) (q : Z → Q) (ch29VertexGlobalForm hD hF) =
      Form.pullback (E := X) (F := E₀) iZ (fun _ : E₀ ↦ delzantCoordinateStdForm (Fin d)) := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  funext z
  obtain ⟨a, ha⟩ := ch29LevelPartialHomeomorph_cover hD hF z
  let p := ch29LevelPartialHomeomorph a
  let b := ch29VertexPartialHomeomorph a.vertex
  let x := p z
  let w := x.1
  let L := ContinuousLinearMap.fst ℝ Y (ch29TorusModel (d-n))
  have hx : x ∈ p.target := p.map_source ha
  have hz : p.symm x = z := p.left_inv ha
  have hbA : b ∈ IsManifold.maximalAtlas IQ ∞ Q := IsManifold.subset_maximalAtlas ⟨a.vertex,rfl⟩
  have hpA : p ∈ IsManifold.maximalAtlas IZ ∞ Z := IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  obtain ⟨hq,hchart⟩ := ch29LevelProjection_chart_fst a z ha
  have hw : w ∈ b.target := by
    change (p z).1 ∈ b.target
    rw [← hchart]
    exact b.map_source hq
  have hqw : b.symm w = q z := by
    change b.symm (p z).1 = q z
    rw [← hchart, b.left_inv hq]
  have hQ : (q : Z → Q) ∘ p.symm =ᶠ[𝓝 x] b.symm ∘ (Prod.fst : X → Y) := by
    filter_upwards [p.open_target.mem_nhds hx] with y hy
    obtain ⟨hyq, hye⟩ := ch29LevelProjection_chart_fst a (p.symm y) (p.map_target hy)
    change q (p.symm y) = b.symm y.1
    rw [p.right_inv hy] at hye
    rw [← hye, b.left_inv hyq]
  have hP' := (contMDiffAt_symm_of_mem_maximalAtlas hpA hx).mdifferentiableAt (by simp)
  have hP := (contMDiffAt_of_mem_maximalAtlas hpA ha).mdifferentiableAt (by simp)
  have hB' := (contMDiffAt_symm_of_mem_maximalAtlas hbA hw).mdifferentiableAt (by simp)
  have hqD := (ch29LevelProjection_contMDiff hD hF).mdifferentiableAt (by simp) (x := p.symm x)
  have hiD := (ch29LevelInclusion_contMDiff hD hF).mdifferentiableAt (by simp) (x := p.symm x)
  have hfst : MDifferentiableAt IZ IQ (Prod.fst : X → Y) x :=
    L.differentiableAt.mdifferentiableAt
  have hQd := hQ.mfderiv_eq (I := IZ) (I' := IQ)
  rw [mfderiv_comp x hqD hP', mfderiv_comp x hB' hfst, mfderiv_eq_fderiv, fderiv_fst, hz] at hQd
  have hId := mfderiv_comp x hiD hP'
  rw [mfderiv_eq_fderiv, hz] at hId
  have hPcomp : p.symm ∘ p =ᶠ[𝓝 z] (id : Z → Z) := by
    filter_upwards [p.open_source.mem_nhds ha] with y hy
    exact p.left_inv hy
  have hPcancel := hPcomp.mfderiv_eq (I := IZ) (I' := IZ)
  rw [mfderiv_comp z hP' hP, mfderiv_id] at hPcancel
  let omega := ch29VertexGlobalForm hD hF
  let Dq := mfderiv IZ IQ (q : Z → Q) z
  let Di := mfderiv IZ IE iZ z
  let Dp := mfderiv IZ IZ p.symm x
  have hamb := ch29LevelInverseChart_ambientForm a x hx
  rw [hId] at hamb
  change (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (Di.comp Dp) =
    (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap L at hamb
  change Dq.comp Dp = (mfderiv IQ IQ b.symm w).comp L at hQd
  have hred := ch29VertexGlobalForm_inAtlas hD hF a.vertex w hw
  change (omega (b.symm w)).compContinuousLinearMap (mfderiv IQ IQ b.symm w) =
    delzantCoordinateStdForm (Fin n) at hred
  rw [hqw] at hred
  have hh : ((omega (q z)).compContinuousLinearMap Dq).compContinuousLinearMap Dp =
      ((delzantCoordinateStdForm (Fin d)).compContinuousLinearMap Di).compContinuousLinearMap Dp := by
    change (omega (q z)).compContinuousLinearMap (Dq.comp Dp) =
      (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (Di.comp Dp)
    rw [hQd]
    apply Eq.trans _ hamb.symm
    change ((omega (q z)).compContinuousLinearMap (mfderiv IQ IQ b.symm w)).compContinuousLinearMap L = _
    rw [hred]
    rfl
  have hh' := congrArg (fun A : X [⋀^Fin 2]→L[ℝ] ℝ ↦
    A.compContinuousLinearMap (mfderiv IZ IZ p z)) hh
  change ((omega (q z)).compContinuousLinearMap Dq).compContinuousLinearMap
      (Dp.comp (mfderiv IZ IZ p z)) =
    ((delzantCoordinateStdForm (Fin d)).compContinuousLinearMap Di).compContinuousLinearMap
      (Dp.comp (mfderiv IZ IZ p z)) at hh'
  change Dp.comp (mfderiv IZ IZ p z) = _ at hPcancel
  rw [hPcancel] at hh'
  apply ContinuousAlternatingMap.ext
  intro u
  exact DFunLike.congr_fun hh' u

#print axioms ch29WholeLevel_pullback_eq

end CannasHarness.Delzant

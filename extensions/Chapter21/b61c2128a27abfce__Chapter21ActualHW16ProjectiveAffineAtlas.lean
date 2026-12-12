import CannasHarness.Chapter21ActualHW16ProjectiveOrbitHomeomorph

/-! The ordinary projective affine charts on the canonical complex scalar
quotient. The coordinate at a nonzero pivot is the family of ratios of all
other entries to that pivot, with one fixed reindexed model throughout. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Topology
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "P" => Projectivization ℂ V
abbrev hw16ProjectiveModel (i₀ : ι) := {j : ι // j ≠ i₀} → ℂ

omit [Fintype ι] in
private theorem hw16ProjectiveSwap_symm_ne (i₀ i j : ι) (hj : j ≠ i) :
    (Equiv.swap i₀ i).symm j ≠ i₀ := by
  intro he
  have h := congrArg (Equiv.swap i₀ i) he
  rw [Equiv.apply_symm_apply,Equiv.swap_apply_left] at h
  exact hj h

omit [Fintype ι] in
private theorem hw16ProjectiveSwap_ne (i₀ i : ι) (j : {j : ι // j ≠ i₀}) :
    Equiv.swap i₀ i j.val ≠ i :=
  fun hj => j.property ((Equiv.swap i₀ i).injective (hj.trans (Equiv.swap_apply_left i₀ i).symm))

omit [Fintype ι] in
def hw16ProjectiveAffineVector (i₀ i : ι) (w : hw16ProjectiveModel i₀) : V :=
  fun j => if hj : j = i then 1 else w ⟨(Equiv.swap i₀ i).symm j,hw16ProjectiveSwap_symm_ne i₀ i j hj⟩

omit [Fintype ι] in
def hw16ProjectiveAffineRead (i₀ i : ι) (v : V) : hw16ProjectiveModel i₀ :=
  fun j => v (Equiv.swap i₀ i j.val) / v i

omit [Fintype ι] in
@[simp]
theorem hw16ProjectiveAffineVector_pivot (i₀ i : ι) (w : hw16ProjectiveModel i₀) :
    hw16ProjectiveAffineVector i₀ i w i = 1 := by simp [hw16ProjectiveAffineVector]

omit [Fintype ι] in
theorem hw16ProjectiveAffineVector_ne_zero (i₀ i : ι) (w : hw16ProjectiveModel i₀) :
    hw16ProjectiveAffineVector i₀ i w ≠ 0 := by
  intro h
  have he := congrFun h i
  rw [hw16ProjectiveAffineVector_pivot] at he
  exact one_ne_zero he

omit [Fintype ι] in
theorem hw16ProjectiveAffineRead_vector (i₀ i : ι) (w : hw16ProjectiveModel i₀) :
    hw16ProjectiveAffineRead i₀ i (hw16ProjectiveAffineVector i₀ i w) = w := by
  funext j
  simp [hw16ProjectiveAffineRead,hw16ProjectiveAffineVector,hw16ProjectiveSwap_ne i₀ i j]

omit [Fintype ι] in
theorem hw16ProjectiveAffineVector_read (i₀ i : ι) (v : V) (h : v i ≠ 0) :
    hw16ProjectiveAffineVector i₀ i (hw16ProjectiveAffineRead i₀ i v) = (v i)⁻¹ • v := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [hw16ProjectiveAffineVector_pivot]
    change 1 = (v i)⁻¹ * v i
    rw [inv_mul_cancel₀ h]
  · simp only [hw16ProjectiveAffineVector,dif_neg hj,hw16ProjectiveAffineRead,
      Equiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

omit [Fintype ι] in
def hw16ProjectiveAffineCoordinate (i₀ i : ι) : P → hw16ProjectiveModel i₀ :=
  Projectivization.lift (fun v => hw16ProjectiveAffineRead i₀ i (v:V)) (by
    intro v w c h
    have hc : c ≠ 0 := fun hc => v.property (by rw [h,hc,zero_smul])
    change hw16ProjectiveAffineRead i₀ i (v:V) = hw16ProjectiveAffineRead i₀ i (w:V)
    rw [h]
    funext j
    change (c * w.val (Equiv.swap i₀ i j.val)) / (c * w.val i) =
      w.val (Equiv.swap i₀ i j.val) / w.val i
    exact mul_div_mul_left _ _ hc)

omit [Fintype ι] in
@[simp]
theorem hw16ProjectiveAffineCoordinate_mk (i₀ i : ι) (v : V) (hv : v ≠ 0) :
    hw16ProjectiveAffineCoordinate i₀ i (Projectivization.mk ℂ v hv) =
      hw16ProjectiveAffineRead i₀ i v := rfl

omit [Fintype ι] [DecidableEq ι] in
def hw16ProjectivePivot (i : ι) : Set P := {p | p.rep i ≠ 0}

omit [Fintype ι] [DecidableEq ι] in
theorem hw16ProjectivePivot_mk (i : ι) (v : V) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ hw16ProjectivePivot i ↔ v i ≠ 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0
  rw [← congrFun hc i]
  change (c : ℂ) * v i ≠ 0 ↔ v i ≠ 0
  simp [Units.ne_zero c]

omit [Fintype ι] [DecidableEq ι] in
theorem hw16ProjectivePivot_isOpen (i : ι) :
    IsOpen (hw16ProjectivePivot i : Set P) := by
  apply (hw16ProjectiveMk_isQuotientMap (ι:=ι)).isOpen_preimage.mp
  have he : (Projectivization.mk' ℂ : {v : V // v ≠ 0} → P) ⁻¹' hw16ProjectivePivot i =
      {v : {v : V // v ≠ 0} | (v:V) i ≠ 0} := by
    ext v
    exact hw16ProjectivePivot_mk i v v.property
  rw [he]
  have hc : Continuous (fun v : {v : V // v ≠ 0} => (v:V) i) :=
    (continuous_apply i).comp continuous_subtype_val
  change IsOpen ((fun v : {v : V // v ≠ 0} => (v:V) i) ⁻¹' {z : ℂ | z ≠ 0})
  exact (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage hc

theorem hw16ProjectiveAffineRead_smoothOn (i₀ i : ι) :
    ContDiffOn ℝ ∞ (hw16ProjectiveAffineRead i₀ i) {v | v i ≠ 0} := by
  apply contDiffOn_pi.mpr
  intro j
  have hi : ContDiffOn ℝ ∞ (fun v : V => (v i)⁻¹) {v | v i ≠ 0} :=
    ((hw16ProjectiveVectorEntry_smooth i : ContDiff ℝ ∞ (fun v : V => v i)).contDiffOn).inv (fun _ hv => hv)
  exact ((hw16ProjectiveVectorEntry_smooth (Equiv.swap i₀ i j.val)).contDiffOn.mul hi)

theorem hw16ProjectiveAffineVector_smooth (i₀ i : ι) :
    ContDiff ℝ ∞ (hw16ProjectiveAffineVector i₀ i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · simpa only [hw16ProjectiveAffineVector,dif_pos hj] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : hw16ProjectiveModel i₀ => (1:ℂ)))
  · simpa only [hw16ProjectiveAffineVector,dif_neg hj] using
      (hw16ProjectiveVectorEntry_smooth
        (⟨(Equiv.swap i₀ i).symm j,hw16ProjectiveSwap_symm_ne i₀ i j hj⟩ : {k : ι // k ≠ i₀}))

theorem hw16ProjectiveAffineCoordinate_continuousOn (i₀ i : ι) :
    ContinuousOn (hw16ProjectiveAffineCoordinate i₀ i) (hw16ProjectivePivot i) := by
  apply hw16ProjectiveMk_isQuotientMap.continuousOn_isOpen_iff (hw16ProjectivePivot_isOpen i) |>.mpr
  exact (hw16ProjectiveAffineRead_smoothOn i₀ i).continuousOn.comp continuous_subtype_val.continuousOn
    (fun v hv => (hw16ProjectivePivot_mk i (v:V) v.property).mp hv)

/-- The standard affine open chart with pivot i and affine coordinates indexed
by the complement of the common basepoint i₀. -/
def hw16ProjectiveAffineChart (i₀ i : ι) : OpenPartialHomeomorph P (hw16ProjectiveModel i₀) where
  toFun := hw16ProjectiveAffineCoordinate i₀ i
  invFun w := Projectivization.mk ℂ (hw16ProjectiveAffineVector i₀ i w)
    (hw16ProjectiveAffineVector_ne_zero i₀ i w)
  source := hw16ProjectivePivot i
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun w _ => (hw16ProjectivePivot_mk i _ _).mpr (by
    rw [hw16ProjectiveAffineVector_pivot]; exact one_ne_zero)
  left_inv' := by
    intro p hp
    induction p using Projectivization.ind with
    | h v hv =>
      have hi := (hw16ProjectivePivot_mk i v hv).mp hp
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨(v i)⁻¹,(hw16ProjectiveAffineVector_read i₀ i v hi).symm⟩
  right_inv' := fun w _ => hw16ProjectiveAffineRead_vector i₀ i w
  open_source := hw16ProjectivePivot_isOpen i
  open_target := isOpen_univ
  continuousOn_toFun := hw16ProjectiveAffineCoordinate_continuousOn i₀ i
  continuousOn_invFun := by
    apply Continuous.continuousOn
    exact hw16ProjectiveMk_isQuotientMap.continuous.comp
      ((hw16ProjectiveAffineVector_smooth i₀ i).continuous.subtype_mk _)

omit [Fintype ι] [DecidableEq ι] in
theorem hw16ProjectivePivot_exists (p : P) : ∃ i : ι, p ∈ hw16ProjectivePivot i := by
  by_contra! h
  apply p.rep_nonzero
  funext i
  exact not_not.mp (h i)

@[implicit_reducible]
def hw16ProjectiveAffineChartedSpace (i₀ : ι) : ChartedSpace (hw16ProjectiveModel i₀) P where
  atlas := Set.range (hw16ProjectiveAffineChart i₀)
  chartAt p := hw16ProjectiveAffineChart i₀ (Classical.choose (hw16ProjectivePivot_exists p))
  mem_chart_source p := Classical.choose_spec (hw16ProjectivePivot_exists p)
  chart_mem_atlas p := ⟨Classical.choose (hw16ProjectivePivot_exists p),rfl⟩

theorem hw16ProjectiveAffineChart_transition_smooth (i₀ i j : ι) :
    ContDiffOn ℝ ∞ ((hw16ProjectiveAffineChart i₀ i).symm.trans (hw16ProjectiveAffineChart i₀ j))
      ((hw16ProjectiveAffineChart i₀ i).symm.trans (hw16ProjectiveAffineChart i₀ j)).source := by
  have h (w : hw16ProjectiveModel i₀)
      (hw : w ∈ ((hw16ProjectiveAffineChart i₀ i).symm.trans (hw16ProjectiveAffineChart i₀ j)).source) :
      hw16ProjectiveAffineVector i₀ i w j ≠ 0 := by
    rw [OpenPartialHomeomorph.trans_source] at hw
    exact (hw16ProjectivePivot_mk j _ _).mp hw.2
  exact (hw16ProjectiveAffineRead_smoothOn i₀ j).comp
    (hw16ProjectiveAffineVector_smooth i₀ i).contDiffOn h

theorem hw16ProjectiveAffine_isManifold (i₀ : ι) :
    letI := hw16ProjectiveAffineChartedSpace i₀
    IsManifold 𝓘(ℝ,hw16ProjectiveModel i₀) ∞ P := by
  letI := hw16ProjectiveAffineChartedSpace i₀
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ Set.range (hw16ProjectiveAffineChart i₀) at he
  change f ∈ Set.range (hw16ProjectiveAffineChart i₀) at hf
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using hw16ProjectiveAffineChart_transition_smooth i₀ i j

#print axioms hw16ProjectiveAffineVector_read
#print axioms hw16ProjectivePivot_isOpen
#print axioms hw16ProjectiveAffineChart
#print axioms hw16ProjectiveAffineChart_transition_smooth
#print axioms hw16ProjectiveAffine_isManifold
end CannasHarness.Smooth.Ch21HW16

import CannasHarness.Chapter28OriginalCircleCriticalLocus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DiscreteSubset

/-! Global original compact Circle-surface moment structure. The finite
critical locus and a positive attained image interval are DERIVED; a
connected-level or single-orbit-level theorem is NOT silently assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactOriginalCircleMoment
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
open CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
open CannasHarness.Chapter28EffectiveSurfacePoleUniqueness
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- The actual native derivative vanishes at an ORIGINAL local extremum,
using its own preferred chart rather than an installed global coordinate. -/
theorem original_local_extremum_critical (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (p : M) (hp : IsLocalMin H p ∨ IsLocalMax H p) :
    (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0 := by
  let κ := chartAt ℂ p
  have hps : p ∈ κ.source := mem_chart_source ℂ p
  have hpt := κ.map_source hps
  have hci : ContinuousAt κ.symm (κ p) :=
    κ.continuousOn_symm.continuousAt (κ.open_target.mem_nhds hpt)
  have he : κ.symm (κ p) = p := κ.left_inv hps
  have hh : IsLocalMin (H ∘ κ.symm) (κ p) ∨ IsLocalMax (H ∘ κ.symm) (κ p) := by
    rcases hp with hp|hp
    · exact Or.inl ((he.symm ▸ hp).comp_continuous hci)
    · exact Or.inr ((he.symm ▸ hp).comp_continuous hci)
  letI : IsManifold MI 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hInv : (mfderiv MI MI κ.symm (κ p) : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
    have h := mfderivWithin_range_extChartAt_symm (I := MI) (x := p)
    simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,Set.range_id,
      mfderivWithin_univ] at h
    convert! h using 1
  have hciM : ContMDiffAt MI MI 1 (κ.symm : ℂ → M) (κ p) :=
    contMDiffOn_chart_symm.contMDiffAt (κ.open_target.mem_nhds hpt)
  have hc := mfderiv_comp (κ p) (hH.mdifferentiableAt (by simp))
    (hciM.mdifferentiableAt (by simp))
  have hdEq : fderiv ℝ (H ∘ κ.symm) (κ p) = (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv,hInv] at hc
    have h := congrArg (fun q : M ↦ (show ℂ →L[ℝ] ℝ from mfderiv MI RI H q)) he
    have hc' : fderiv ℝ (H ∘ κ.symm) (κ p) =
        (show ℂ →L[ℝ] ℝ from mfderiv MI RI H (κ.symm (κ p))) := by
      convert! hc using 1
    exact hc'.trans h
  have hd : HasFDerivAt (H ∘ κ.symm) (mfderiv MI RI H p) (κ p) := by
    rw [← hdEq]
    exact ((hH.contMDiffAt.comp (κ p) hciM).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  exact hh.elim (fun h ↦ h.hasFDerivAt_eq_zero hd) (fun h ↦ h.hasFDerivAt_eq_zero hd)

/-- Local extrema of the ORIGINAL Hamiltonian are actual full-Circle
fixed points, with no separate critical/fixed correspondence input. -/
theorem original_local_extremum_fixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (p : M) (hp : IsLocalMin H p ∨ IsLocalMax H p) : ∀ u : Circle, ψ.action u p = p :=
  (original_moment_critical_iff_fixed ψ η H hHam p).mp
    (original_local_extremum_critical H hH p hp)

variable [T2Space M] [PreconnectedSpace M]

/-- Every ORIGINAL moment critical point is a strict local maximum or
minimum. The weight, chart and absence of a saddle are constructed. -/
theorem original_critical_strict_extremum
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form)
    (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (p : M) (hp : (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ((∀ q ∈ W, q ≠ p → H q < H p) ∨ (∀ q ∈ W, q ≠ p → H p < H q)) := by
  have hfix := (original_moment_critical_iff_fixed ψ η H hHam p).mp hp
  have hIso := original_effective_fixedPoint_isolated ψ η hEff p hfix hη
  obtain ⟨k,hk,e,hep,he0,_heF,_heI,heSrc,heEq,_heForm,heMoment⟩ :=
    exists_original_surface_boundaryNormal ψ η p hfix hη H hH hHam hIso
  have hpw := original_effective_weight_primitive ψ hEff p k hk e hep heSrc heEq
  refine ⟨e.source,e.open_source,hep,?_⟩
  rcases hpw with hk|hk
  · exact Or.inl (fun q hq hne ↦
      (constructed_original_normal_strict_extremum H p k e hep he0 heMoment hq hne).1 (by omega))
  · exact Or.inr (fun q hq hne ↦
      (constructed_original_normal_strict_extremum H p k e hep he0 heMoment hq hne).2 (by omega))

variable [CompactSpace M]

/-- The ORIGINAL common fixed locus is finite, not merely its image under
H. Its true induced topology is compact and its isolation is derived. -/
theorem original_fixed_locus_finite
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form) :
    {p : M | ∀ u : Circle, ψ.action u p = p}.Finite := by
  let F : Set M := {p | ∀ u : Circle, ψ.action u p = p}
  have hclosed : IsClosed F := by
    have he : F = ⋂ u : Circle, {p : M | ψ.action u p = p} := by ext p;simp [F]
    rw [he]
    apply isClosed_iInter
    intro u
    have hc : Continuous (ψ.action u) :=
      (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous
    exact isClosed_eq hc continuous_id
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : DiscreteTopology F := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro p
    obtain ⟨U,hU,hp,hIso⟩ := original_effective_fixedPoint_isolated ψ η hEff p.val p.property hη
    have he : (Subtype.val : F → M) ⁻¹' U = {p} := by
      ext q
      constructor
      · intro hq
        exact Subtype.ext (hIso q.val hq q.property)
      · intro hq
        rw [Set.mem_singleton_iff.mp hq]
        exact hp
    rw [← he]
    exact hU.preimage continuous_subtype_val
  have hfin : Finite F := finite_of_compact_of_discrete
  exact Set.toFinite F

/-- Finite ORIGINAL critical points and therefore finite ORIGINAL
critical heights, without a moment-fiber connectedness hypothesis. -/
theorem original_critical_locus_and_values_finite
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form)
    (H : M → ℝ)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v]) :
    {p : M | (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0}.Finite ∧
      (H '' {p : M | (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0}).Finite := by
  have he : {p : M | (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0} =
      {p : M | ∀ u : Circle, ψ.action u p = p} := by
    ext p
    exact original_moment_critical_iff_fixed ψ η H hHam p
  rw [he]
  have hf := original_fixed_locus_finite ψ η hEff hη
  exact ⟨hf,hf.image H⟩

variable [Nonempty M]

omit [T2Space M] in
/-- The true original image is a POSITIVE attained closed interval.
Global bounds and extremal fixed points are OUTPUTS, not assumptions.
This proves at least two fixed points, not yet exactly two. -/
theorem original_positive_interval_and_extremal_fixed_points
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective) (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v]) :
    ∃ (a b : ℝ) (pMin pMax : M), a < b ∧ pMin ≠ pMax ∧ H pMin = a ∧ H pMax = b ∧
      (∀ q : M, a ≤ H q ∧ H q ≤ b) ∧ Set.range H = Icc a b ∧
      (∀ u : Circle, ψ.action u pMin = pMin) ∧ (∀ u : Circle, ψ.action u pMax = pMax) := by
  obtain ⟨pMin,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hH.continuous.continuousOn
  obtain ⟨pMax,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hH.continuous.continuousOn
  have hlow (q : M) : H pMin ≤ H q := hmin (mem_univ q)
  have hupp (q : M) : H q ≤ H pMax := hmax (mem_univ q)
  have hpMin : ∀ u : Circle, ψ.action u pMin = pMin :=
    original_local_extremum_fixed ψ η H hH hHam pMin (Or.inl (Filter.Eventually.of_forall hlow))
  have hpMax : ∀ u : Circle, ψ.action u pMax = pMax :=
    original_local_extremum_fixed ψ η H hH hHam pMax (Or.inr (Filter.Eventually.of_forall hupp))
  have hlt : H pMin < H pMax := by
    by_contra! hle
    have he (q : M) : H q = H pMin := le_antisymm ((hupp q).trans hle) (hlow q)
    have hconst : H = fun _ ↦ H pMin := funext he
    have hfix (q : M) : ∀ u : Circle, ψ.action u q = q := by
      apply (original_moment_critical_iff_fixed ψ η H hHam q).mp
      rw [hconst,mfderiv_const]
    have hneg : (-1 : Circle) = 1 := hEff (-1) (fun q ↦ hfix q (-1))
    have hh := congrArg (fun u : Circle ↦ (u : ℂ)) hneg
    norm_num at hh
  refine ⟨H pMin,H pMax,pMin,pMax,hlt,?_,rfl,rfl,fun q ↦ ⟨hlow q,hupp q⟩,?_,hpMin,hpMax⟩
  · intro he
    exact hlt.ne (congrArg H he)
  · apply subset_antisymm
    · rintro _ ⟨q,rfl⟩
      exact ⟨hlow q,hupp q⟩
    · intro t ht
      exact intermediate_value_univ pMin pMax hH.continuous ht

end CannasHarness.Chapter28CompactOriginalCircleMoment

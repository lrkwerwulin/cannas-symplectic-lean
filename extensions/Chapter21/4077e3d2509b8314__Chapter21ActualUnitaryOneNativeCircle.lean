import CannasHarness.Chapter21ActualUnitaryOneCircle
import CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas §21.2, PDF p136 b003. A literal atlas on the actual one-by-one
unitary matrix subtype: its two cut charts read the phase of the unique
entry. This is compared to the previously constructed native atlas on
the very same geometric unit circle. Smoothness on the matrix carrier
is detected by its actual ambient linear-matrix inclusion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold Matrix.Norms.Elementwise
namespace CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter29LiteralBookCylinderSphere (BookUnitPhase bookPhase_norm)
open CannasHarness.Chapter29LiteralBookSpherePhaseClock (phaseClockReadout)
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio (bookUnitize bookUnitizeValue bookUnitizeValue_of_ne)
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters (bookNativeUnitize_contMDiffAt)

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IM" => 𝓘(ℝ,Mat)

local instance : ChartedSpace Mat Mat := chartedSpaceSelf Mat
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

/-- The two actual cut charts on the unitary matrix carrier. -/
def unitaryOneCutChart (k : Bool) : OpenPartialHomeomorph U1 ℝ :=
  actualUnitaryOneCircle.transOpenPartialHomeomorph (bookPhaseClockChart k)

theorem unitaryOneCutChart_source (k : Bool) (A : U1) :
    A ∈ (unitaryOneCutChart k).source ↔ phaseChartSign k * entry A.val ≠ -1 :=
  Iff.rfl

theorem unitaryOneCutChart_apply (k : Bool) (A : U1) :
    unitaryOneCutChart k A = (phaseChartSign k * entry A.val).arg / (2 * Real.pi) :=
  rfl

theorem unitaryOneCutChart_symm_matrix (k : Bool) (t : ℝ) :
    ((unitaryOneCutChart k).symm t).val = matrixOf (phaseChartParameter k t).val :=
  rfl

theorem unitaryOneCutChart_cover (A : U1) :
    A ∈ (unitaryOneCutChart false).source ∨ A ∈ (unitaryOneCutChart true).source :=
  bookPhaseClockChart_cover (actualUnitaryOneCircle A)

/-- The literal partial homeomorphisms on full open overlap are equal,
including their source/target and not just coordinate germs. -/
theorem unitaryOneCutChart_transition (a b : Bool) :
    (unitaryOneCutChart a).symm.trans (unitaryOneCutChart b) =
      (bookPhaseClockChart a).symm.trans (bookPhaseClockChart b) := by
  simp only [unitaryOneCutChart, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
  rw [← OpenPartialHomeomorph.trans_assoc actualUnitaryOneCircle.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph,
    ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
    Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]

@[implicit_reducible]
def unitaryOneNativeChartedSpace : ChartedSpace ℝ U1 := by
  classical
  refine {
    atlas := {e | ∃ k : Bool, e = unitaryOneCutChart k}
    chartAt := fun A => if A ∈ (unitaryOneCutChart false).source
      then unitaryOneCutChart false else unitaryOneCutChart true
    mem_chart_source := ?_
    chart_mem_atlas := ?_
  }
  · intro A
    split_ifs with h
    · exact h
    · exact (unitaryOneCutChart_cover A).resolve_left h
  · intro A
    split_ifs
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

attribute [local instance] unitaryOneNativeChartedSpace

theorem unitaryOneCutChart_mem_atlas (k : Bool) :
    unitaryOneCutChart k ∈ atlas ℝ U1 := ⟨k,rfl⟩

theorem unitaryOne_isManifold : IsManifold IP ∞ U1 := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  change ∃ k : Bool, e = unitaryOneCutChart k at he
  change ∃ k : Bool, f = unitaryOneCutChart k at hf
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.range_id, Set.inter_univ, Set.preimage_id_eq, id_eq,
    unitaryOneCutChart_transition a b] using phaseClockTransition_smooth a b

attribute [local instance] unitaryOne_isManifold

theorem unitaryOneCircle_contMDiff :
    ContMDiff IP IP ∞ (actualUnitaryOneCircle : U1 → BookUnitPhase) := by
  intro A
  obtain ⟨k,hk⟩ : ∃ k : Bool, A ∈ (unitaryOneCutChart k).source := by
    rcases unitaryOneCutChart_cover A with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hc : actualUnitaryOneCircle A ∈ (bookPhaseClockChart k).source := hk
  have he := IsManifold.subset_maximalAtlas (I := IP) (n := ∞) (unitaryOneCutChart_mem_atlas k)
  have hf := IsManifold.subset_maximalAtlas (I := IP) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  apply (contMDiffWithinAt_univ).mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hk hc).mpr
    ⟨actualUnitaryOneCircle.continuous.continuousWithinAt, ?_⟩
  let e := bookPhaseClockChart k
  change ContDiffWithinAt ℝ ∞
    (fun t : ℝ => e (actualUnitaryOneCircle (actualUnitaryOneCircle.symm (e.symm t))))
    _ (e (actualUnitaryOneCircle A))
  apply (contDiff_id.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds (e.map_source hc)] with t ht
  change e (actualUnitaryOneCircle (actualUnitaryOneCircle.symm (e.symm t))) = t
  rw [actualUnitaryOneCircle.apply_symm_apply, e.right_inv ht]

theorem unitaryOneCircle_inverse_contMDiff :
    ContMDiff IP IP ∞ (actualUnitaryOneCircle.symm : BookUnitPhase → U1) := by
  intro u
  obtain ⟨k,hk⟩ : ∃ k : Bool, u ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover u with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hc : actualUnitaryOneCircle.symm u ∈ (unitaryOneCutChart k).source := by
    change actualUnitaryOneCircle (actualUnitaryOneCircle.symm u) ∈ (bookPhaseClockChart k).source
    rwa [actualUnitaryOneCircle.apply_symm_apply]
  have he := IsManifold.subset_maximalAtlas (I := IP) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have hf := IsManifold.subset_maximalAtlas (I := IP) (n := ∞) (unitaryOneCutChart_mem_atlas k)
  apply (contMDiffWithinAt_univ).mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hk hc).mpr
    ⟨actualUnitaryOneCircle.symm.continuous.continuousWithinAt, ?_⟩
  let e := bookPhaseClockChart k
  change ContDiffWithinAt ℝ ∞
    (fun t : ℝ => e (actualUnitaryOneCircle (actualUnitaryOneCircle.symm (e.symm t))))
    _ (e u)
  apply (contDiff_id.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds (e.map_source hk)] with t ht
  change e (actualUnitaryOneCircle (actualUnitaryOneCircle.symm (e.symm t))) = t
  rw [actualUnitaryOneCircle.apply_symm_apply, e.right_inv ht]

/-- The exact matrix-entry homeomorphism of the preceding package is a
diffeomorphism to the already checked geometric round-circle atlas. -/
def unitaryOneCircleDiffeomorph : U1 ≃ₘ⟮IP,IP⟯ BookUnitPhase where
  toEquiv := actualUnitaryOneCircle.toEquiv
  contMDiff_toFun := unitaryOneCircle_contMDiff
  contMDiff_invFun := unitaryOneCircle_inverse_contMDiff

theorem unitaryOneIncl_contMDiff : ContMDiff IP IM ∞ (Subtype.val : U1 → Mat) := by
  let L := actualAmbientEntry.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContMDiff IC IM ∞ (L : ℂ → Mat) := L.contDiff.contMDiff
  have h₁ : ContMDiff IP IM ∞ ((L : ℂ → Mat) ∘ (Subtype.val ∘ actualUnitaryOneCircle)) :=
    h.comp (bookNativeUnitPhase_val_contMDiff.comp unitaryOneCircle_contMDiff)
  have he : (L : ℂ → Mat) ∘ (Subtype.val ∘ actualUnitaryOneCircle) =
      (Subtype.val : U1 → Mat) := funext fun A => matrixOf_entry A.val
  exact he ▸ h₁

private theorem unitaryOneUnitize (A : U1) :
    bookUnitize (entry A.val) = actualUnitaryOneCircle A := by
  apply Subtype.ext
  change bookUnitizeValue (entry A.val) = entry A.val
  have h : ‖entry A.val‖ = 1 := bookPhase_norm (actualUnitaryOneCircle A)
  have hn : entry A.val ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  rw [bookUnitizeValue_of_ne hn,h,Complex.ofReal_one,div_one]

/-- On the literal matrix carrier, smoothness is detected by the actual
embedded map to ambient singleton matrices (not just a topological change
of carrier). Normalization is used only at nonzero, already unitary slots. -/
theorem unitaryOne_contMDiffAt_iff_ambient
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {J : ModelWithCorners ℝ E H} {f : X → U1} {x : X} :
    ContMDiffAt J IP ∞ f x ↔
      ContMDiffAt J IM ∞ (fun z => (f z).val) x := by
  constructor
  · intro h
    exact unitaryOneIncl_contMDiff.contMDiffAt.comp x h
  · intro h
    let L := actualAmbientEntry.toContinuousLinearEquiv.toContinuousLinearMap
    have h₁ : ContMDiffAt J IC ∞ (fun z => entry (f z).val) x :=
      L.contDiff.contMDiff.contMDiffAt.comp x h
    have ho : ‖entry (f x).val‖ = 1 := bookPhase_norm (actualUnitaryOneCircle (f x))
    have hn : entry (f x).val ≠ 0 := norm_ne_zero_iff.mp (ho.trans_ne one_ne_zero)
    have h₂ := (bookNativeUnitize_contMDiffAt (entry (f x).val) hn).comp x h₁
    have h₃ : (bookUnitize ∘ fun z => entry (f z).val) = actualUnitaryOneCircle ∘ f :=
      funext fun z => unitaryOneUnitize (f z)
    rw [h₃] at h₂
    have hf : actualUnitaryOneCircle.symm ∘ (actualUnitaryOneCircle ∘ f) = f :=
      funext fun z => actualUnitaryOneCircle.symm_apply_apply (f z)
    rw [← hf]
    exact unitaryOneCircle_inverse_contMDiff.contMDiffAt.comp x h₂

#print axioms unitaryOneCutChart_source
#print axioms unitaryOneCutChart_apply
#print axioms unitaryOneCutChart_symm_matrix
#print axioms unitaryOneCutChart_transition
#print axioms unitaryOne_isManifold
#print axioms unitaryOneCircleDiffeomorph
#print axioms unitaryOneIncl_contMDiff
#print axioms unitaryOne_contMDiffAt_iff_ambient
end CannasHarness.Chapter21ActualUnitaryOneNativeCircle

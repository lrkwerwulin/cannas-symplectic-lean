import CannasHarness.Chapter20NativeHamiltonianOverlap

/-!
Cannas da Silva §20.3, PDF131 printed p.123 b001, b002 and b005:
a genuine native Hamiltonian glued on the literal covered open part of
the original cotangent total space. Coverage is supplied patch by patch,
and no assertion on an uncovered base point is made.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeHamiltonianGluing

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeLegendrePartial
open CannasHarness.Chapter20NativeHamiltonianPatch
open CannasHarness.Chapter20NativeHamiltonianOverlap

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "TR" => TangentBundle IE M
local notation "D" => Covector E
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "PD" => PatchData (E := E) (M := M)

/-- The base really covered by the supplied chart family. -/
def coveredBase {F : TR → ℝ} (a : ι → PD F) : Opens M :=
  ⟨⋃ i, (chartAt E (a i).center).source,
    isOpen_iUnion (fun i => (chartAt E (a i).center).open_source)⟩

/-- One genuine open chart patch of the stock native cotangent total space. -/
def cotangentPatch {F : TR → ℝ} (a : PD F) : Opens CR :=
  ⟨a.nativeChart.source,a.nativeChart_open_source⟩

/-- Literal union of the original cotangent chart sources, with the stock
open-submanifold structure. This does not redefine the cotangent bundle. -/
def coveredCotangent {F : TR → ℝ} (a : ι → PD F) : Opens CR :=
  ⟨⋃ i, (a i).nativeChart.source,isOpen_iUnion (fun i => (a i).nativeChart_open_source)⟩

theorem coveredCotangent_is_exact_union {F : TR → ℝ} (a : ι → PD F) :
    (coveredCotangent a : Set CR) = ⋃ i, (cotExtChart (E := E) (a i).center).source :=
  rfl

theorem coveredCotangent_is_full_fibers_over_covered_base {F : TR → ℝ} (a : ι → PD F) :
    (coveredCotangent a : Set CR) = (fun w : CR => w.proj) ⁻¹' (coveredBase a : Set M) := by
  ext w
  change w ∈ (⋃ i, (cotExtChart (E := E) (a i).center).source) ↔
    w.proj ∈ (⋃ i, (chartAt E (a i).center).source)
  simp only [mem_iUnion]
  refine exists_congr fun i => ?_
  rw [cotExtChart_source_patch]
  exact mem_preimage

/-- Every covered base point is reached and no uncovered point is reached;
a literal stock zero covector gives the witness over each covered point. -/
theorem proj_of_coveredCotangent_range {F : TR → ℝ} (a : ι → PD F) :
    Set.range (fun w : coveredCotangent a => (w : CR).proj) = (coveredBase a : Set M) := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    have hw : (w : CR) ∈ (coveredCotangent a : Set CR) := w.property
    rw [coveredCotangent_is_full_fibers_over_covered_base a] at hw
    exact hw
  · intro hx
    let w : CR := zeroCot (E := E) x
    have hw : w ∈ (coveredCotangent a : Set CR) := by
      rw [coveredCotangent_is_full_fibers_over_covered_base a]
      exact hx
    exact ⟨⟨w,hw⟩,rfl⟩

theorem cotangentPatch_le_covered {F : TR → ℝ} (a : ι → PD F) (i : ι) :
    cotangentPatch (a i) ≤ coveredCotangent a := by
  intro w hw
  exact mem_iUnion.mpr ⟨i,hw⟩

/-- The real open-submanifold inclusion of one exact native patch. -/
abbrev patchInclusion {F : TR → ℝ} (a : ι → PD F) (i : ι) :
    cotangentPatch (a i) → coveredCotangent a :=
  Opens.inclusion (cotangentPatch_le_covered a i)

theorem patchInclusion_smooth {F : TR → ℝ} (a : ι → PD F) (i : ι) :
    ContMDiff IC IC ∞ (patchInclusion a i : cotangentPatch (a i) → coveredCotangent a) :=
  contMDiff_inclusion (cotangentPatch_le_covered a i)

theorem covered_point_has_chart {F : TR → ℝ} (a : ι → PD F) (w : coveredCotangent a) :
    ∃ i, (w : CR) ∈ (a i).nativeChart.source :=
  mem_iUnion.mp w.property

variable [CompleteSpace E]

/-- The scalar is defined on the actual open submanifold, with no extension
or default value on any uncovered native covector. -/
def gluedHamiltonian {F : TR → ℝ} (a : ι → PD F) (w : coveredCotangent a) : ℝ :=
  (a (covered_point_has_chart a w).choose).originalH (w : CR)

/-- This equality holds on every represented patch, not only on whichever
patch was chosen in the definition. -/
theorem gluedHamiltonian_eq_on_each_patch {F : TR → ℝ} (a : ι → PD F) (i : ι)
    (w : coveredCotangent a) (hw : (w : CR) ∈ (a i).nativeChart.source) :
    gluedHamiltonian a w = (a i).originalH (w : CR) := by
  let j := (covered_point_has_chart a w).choose
  have hj : (w : CR) ∈ (a j).nativeChart.source := (covered_point_has_chart a w).choose_spec
  have hov : (w : CR) ∈ (a j).overlap (a i) := by
    rw [(a j).overlap_eq_chart_sources (a i)]
    exact ⟨hj,hw⟩
  exact (a j).native_H_agrees_on_overlap (a i) (w : CR) hov

/-- Literal restriction along the genuine open inclusion preserves the
local Hamiltonian value on the original native covector. -/
theorem gluedHamiltonian_exact_restriction {F : TR → ℝ} (a : ι → PD F) (i : ι) :
    gluedHamiltonian a ∘ patchInclusion a i = (fun w : cotangentPatch (a i) =>
      (a i).originalH (w : CR)) := by
  funext w
  exact gluedHamiltonian_eq_on_each_patch a i (patchInclusion a i w) w.property

/-- Genuine C∞ of the glued scalar on the stock inherited manifold
structure of the exact open union. -/
theorem gluedHamiltonian_intrinsic_smooth {F : TR → ℝ} (a : ι → PD F) :
    ContMDiff IC 𝓘(ℝ,ℝ) ∞ (gluedHamiltonian a : coveredCotangent a → ℝ) := by
  intro w
  obtain ⟨i,hi⟩ := covered_point_has_chart a w
  let p := a i
  have hP := nativeHamiltonianPatch_actual_smooth p.center F p.smoothOn
    p.fibersBijective p.fibersRegular
  have hPa : ContMDiffOn IC 𝓘(ℝ,ℝ) ∞ p.originalH p.nativeChart.source := hP
  have hAt : ContMDiffAt IC 𝓘(ℝ,ℝ) ∞ p.originalH (w : CR) :=
    hPa.contMDiffAt (p.nativeChart_open_source.mem_nhds hi)
  have hSub : ContMDiffAt IC 𝓘(ℝ,ℝ) ∞ (fun v : coveredCotangent a => p.originalH (v : CR)) w :=
    (contMDiffAt_subtype_iff (I := IC) (I' := 𝓘(ℝ,ℝ)) (U := coveredCotangent a)
      (f := p.originalH) (x := w)).mpr hAt
  have hOpen : IsOpen ((Subtype.val : coveredCotangent a → CR) ⁻¹' p.nativeChart.source) :=
    p.nativeChart_open_source.preimage continuous_subtype_val
  have hG : gluedHamiltonian a =ᶠ[𝓝 w] (fun v : coveredCotangent a => p.originalH (v : CR)) := by
    filter_upwards [hOpen.mem_nhds (show w ∈
      (Subtype.val : coveredCotangent a → CR) ⁻¹' p.nativeChart.source from hi)] with v hv
    exact gluedHamiltonian_eq_on_each_patch a i v hv
  exact hSub.congr_of_eventuallyEq hG

/-- The simultaneous exact restrictions determine the function on this
literal open union, whether or not the family covers the original base. -/
theorem gluedHamiltonian_unique {F : TR → ℝ} (a : ι → PD F) (K : coveredCotangent a → ℝ)
    (hK : ∀ i, K ∘ patchInclusion a i = (fun w : cotangentPatch (a i) =>
      (a i).originalH (w : CR))) : K = gluedHamiltonian a := by
  funext w
  obtain ⟨i,hi⟩ := covered_point_has_chart a w
  let v : cotangentPatch (a i) := ⟨(w : CR),hi⟩
  have hv : patchInclusion a i v = w := Subtype.ext rfl
  have h := congrFun (hK i) v
  change K (patchInclusion a i v) = (a i).originalH (w : CR) at h
  rw [hv] at h
  exact h.trans (gluedHamiltonian_eq_on_each_patch a i w hi).symm

#print axioms coveredCotangent_is_full_fibers_over_covered_base
#print axioms proj_of_coveredCotangent_range
#print axioms cotangentPatch_le_covered
#print axioms patchInclusion_smooth
#print axioms gluedHamiltonian_eq_on_each_patch
#print axioms gluedHamiltonian_exact_restriction
#print axioms gluedHamiltonian_intrinsic_smooth
#print axioms gluedHamiltonian_unique

end CannasHarness.Chapter20NativeHamiltonianGluing

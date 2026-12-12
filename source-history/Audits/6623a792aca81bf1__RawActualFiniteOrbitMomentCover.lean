import CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace RawActualFiniteOrbitMomentCover
open CannasHarness.Smooth
open CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge

/-- A genuine nontrivial circle orbit is recovered as the full
height-zero fiber from its identity on the smaller open strip. -/
theorem raw_circle_height_orbit :
    (Prod.snd : Circle×ℝ→ℝ) ⁻¹' ({0}:Set ℝ)=range (fun t : Circle↦(t,(0:ℝ))) := by
  let W : Set (Circle×ℝ) := (Prod.snd : Circle×ℝ→ℝ) ⁻¹' Ioo (-1:ℝ) 1
  have hConn : IsPreconnected ((Prod.snd : Circle×ℝ→ℝ) ⁻¹' ({0}:Set ℝ)) := by
    have he : (Prod.snd : Circle×ℝ→ℝ) ⁻¹' ({0}:Set ℝ)=univ×ˢ({0}:Set ℝ) := by ext x; simp
    rw [he]
    exact isPreconnected_univ.prod isPreconnected_singleton
  exact connectedMomentFiber_eq_actualOpenOrbit Prod.snd 0 (fun t : Circle↦(t,0))
    (continuous_id.prodMk continuous_const) (fun _↦rfl) hConn W (isOpen_Ioo.preimage continuous_snd)
    (by rintro _ ⟨t,rfl⟩; change (0:ℝ)∈Ioo (-1:ℝ) 1; norm_num)
    (fun x _ hx↦⟨x.1,Prod.ext rfl hx.symm⟩)

local instance unitTrivialAction : MulAction Unit ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev rawTop : Opens ℝ := ⊤
abbrev rawMomM : ℝ→ℝ := id
def rawMomN : ℝ→ℝ := fun y↦y-2
abbrev rawΩ : Form ℝ ℝ 2 := fun _↦0
local notation "IR" => 𝓘(ℝ,ℝ)
abbrev rawCM : Continuous rawMomM := continuous_id
theorem rawCN : Continuous rawMomN := continuous_id.sub continuous_const

/-- Nonidentity change of marking of the moment coordinate: a
genuine translation on the carrier with the inverse translation
on the actual open subtype. The one-dimensional form is zero. -/
def rawTranslate : ActualOpenHamiltonianComparison (G:=Unit) rawMomM rawMomN rawΩ rawΩ := by
  let f : rawTop → rawTop := fun x↦⟨x.val+2,by simp⟩
  let g : rawTop → rawTop := fun y↦⟨y.val-2,by simp⟩
  have hf : ContMDiff IR IR ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff rawTop f).mp
    exact (contDiff_id.add contDiff_const).contMDiff.comp contMDiff_subtype_val
  have hg : ContMDiff IR IR ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff rawTop g).mp
    exact (contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_subtype_val
  let C : Diffeomorph IR IR rawTop rawTop ∞ := ⟨⟨f,g,
    by intro x; apply Subtype.ext; change (x.val+2)-2=x.val; ring,
    by intro y; apply Subtype.ext; change (y.val-2)+2=y.val; ring⟩,hf,hg⟩
  refine ⟨rawTop,rawTop,C,?_,?_,?_⟩
  · intro x
    change (x.val+2)-2=x.val
    ring
  · funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · intro a x hx hax
    rfl

abbrev rawW := Ioo (-1:ℝ) 1
def rawRestricted :
    ActualNativeSaturatedComparison (G:=Unit) rawMomM rawMomN rawΩ rawΩ rawCM rawCN rawW isOpen_Ioo :=
  actualSaturatedRestrict rawMomM rawMomN rawΩ rawΩ rawCM rawCN rawW isOpen_Ioo
    rawTranslate (fun x _↦by change x∈(⊤:Opens ℝ); exact trivial)
    (fun y _↦by change y∈(⊤:Opens ℝ); exact trivial)

/-- The narrowed true chart sends the actual point 0 to 2 and its
narrowed inverse sends 2 to 0. The target open set is NOT the
original source window translated syntactically; it is ν⁻¹' U. -/
theorem raw_translation_both_directions :
    (rawRestricted.chart ⟨0, by change (0:ℝ)∈rawW; norm_num⟩ : ℝ)=2 ∧
      (rawRestricted.chart.symm ⟨2,by change (2:ℝ)-2∈rawW; norm_num⟩ : ℝ)=0 := by
  constructor
  · change (0:ℝ)+2=2
    norm_num
  · change (2:ℝ)-2=0
    norm_num

/-- Actually choose a finite subcover from infinitely many possible
open moment windows around the compact marked interval. -/
theorem raw_compact_interval_finite_translated_cover :
    Nonempty (ActualFiniteNativeMomentComparisonCover (G:=Unit)
      rawMomM rawMomN rawΩ rawΩ rawCM rawCN (Icc (0:ℝ) 1)) := by
  apply exists_actualFiniteNativeMomentComparisonCover rawMomM rawMomN rawΩ rawΩ rawCM rawCN _ isCompact_Icc
  intro q _
  have hq : q∈Ioo (q-1) (q+1) := by constructor <;> linarith
  exact ⟨Ioo (q-1) (q+1),isOpen_Ioo,hq,
    ⟨actualSaturatedRestrict rawMomM rawMomN rawΩ rawΩ rawCM rawCN _ isOpen_Ioo
      rawTranslate (fun x _↦by change x∈(⊤:Opens ℝ); exact trivial)
    (fun y _↦by change y∈(⊤:Opens ℝ); exact trivial)⟩⟩

end RawActualFiniteOrbitMomentCover

#print axioms CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit.connectedMomentFiber_eq_actualOpenOrbit
#print axioms CannasHarness.Chapter28NativeSaturatedMomentComparison.actualSaturatedRestrict
#print axioms CannasHarness.Chapter28NativeSaturatedMomentComparison.exists_actualSaturatedComparison_of_orbitGerm
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.actualFiniteCoverComp
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.actualFiniteCoverComp_forward
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.actualFiniteCoverComp_backward
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.actualFiniteCoverComp_form
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.actualFiniteCoverComp_equivariance
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.exists_actualFiniteNativeMomentComparisonCover
#print axioms CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover.exists_actualFiniteNativeMomentComparisonCover_of_orbitGerms
#print axioms RawActualFiniteOrbitMomentCover.raw_circle_height_orbit
#print axioms RawActualFiniteOrbitMomentCover.raw_translation_both_directions
#print axioms RawActualFiniteOrbitMomentCover.raw_compact_interval_finite_translated_cover

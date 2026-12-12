import CannasHarness.Chapter26ActualHW20NativeCPMomentZeroQuotient
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The genuine orbit quotient with its reduction atlas

No topology is installed on a stand-in type. The orbit quotient
already has its ordinary quotient topology, verified via the actual
homogeneous projection. Its native charts are exact projective
coordinates of the quotient classes.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

abbrev HW20ReducedOrbit (m : ℕ) :=
  MulAction.orbitRel.Quotient Circle (HW20MomentZero m)

variable (n : ℕ)
local notation "N" => Fin (n+1)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "Q" => HW20ReducedOrbit n
local notation "IP" => 𝓘(ℝ,F)

def hw20ReductionChart (i : N) : OpenPartialHomeomorph Q F :=
  (hw20ActualMomentZeroQuotientHomeo n).transOpenPartialHomeomorph (hw16ProjectiveAffineChart 0 i)

private theorem hw20ReductionChart_transition (i j : N) :
    (hw20ReductionChart n i).symm.trans (hw20ReductionChart n j) =
      (hw16ProjectiveAffineChart 0 i).symm.trans (hw16ProjectiveAffineChart 0 j) := by
  let H := hw20ActualMomentZeroQuotientHomeo n
  let a := hw16ProjectiveAffineChart (0 : N) i
  let b := hw16ProjectiveAffineChart (0 : N) j
  change (H.transOpenPartialHomeomorph a).symm.trans (H.transOpenPartialHomeomorph b) = _
  rw [H.transOpenPartialHomeomorph_eq_trans,H.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc,← OpenPartialHomeomorph.trans_assoc H.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph,← Homeomorph.trans_toOpenPartialHomeomorph,
    H.symm_trans_self,Homeomorph.refl_toOpenPartialHomeomorph,OpenPartialHomeomorph.refl_trans]

/-- The ordinary quotient topology is kept; the smooth atlas is on
this literal orbit quotient. -/
scoped instance hw20ReductionChartedSpace (m : ℕ) :
    ChartedSpace (HW20CPModel m) (HW20ReducedOrbit m) where
  atlas := Set.range (hw20ReductionChart m)
  chartAt q := (hw20ActualMomentZeroQuotientHomeo m).transOpenPartialHomeomorph
    (chartAt (HW20CPModel m) (hw20ActualMomentZeroQuotientHomeo m q))
  mem_chart_source q := mem_chart_source (HW20CPModel m) (hw20ActualMomentZeroQuotientHomeo m q)
  chart_mem_atlas q := ⟨Classical.choose (hw16ProjectivePivot_exists (hw20ActualMomentZeroQuotientHomeo m q)),rfl⟩

scoped instance hw20ReductionIsManifold (m : ℕ) :
    IsManifold 𝓘(ℝ,HW20CPModel m) ∞ (HW20ReducedOrbit m) := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ Set.range (hw20ReductionChart m) at he
  change f ∈ Set.range (hw20ReductionChart m) at hf
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,Set.preimage_id,Set.range_id,Set.inter_univ,hw20ReductionChart_transition]
    using hw16ProjectiveAffineChart_transition_smooth 0 i j

private theorem hw20Reduction_chartAt_target (p : P) : (chartAt F p).target = univ := rfl

/-- The precise previously topological identification is now a
genuine diffeomorphism in the actual quotient atlas. -/
def hw20ActualReductionDiffeo : Q ≃ₘ⟮IP,IP⟯ P := by
  let H := hw20ActualMomentZeroQuotientHomeo n
  refine {
    toEquiv := H.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro q
    change ContMDiffAt IP IP ∞ H q
    refine contMDiffAt_iff.mpr ⟨H.continuous.continuousAt,?_⟩
    let C := chartAt F (H q)
    have ht : C.target = univ := hw20Reduction_chartAt_target n (H q)
    have hE : (extChartAt IP (H q) ∘ H ∘ (extChartAt IP q).symm) = id := by
      funext w
      change C (H (H.symm (C.symm w))) = w
      rw [H.apply_symm_apply,C.right_inv (ht.symm ▸ mem_univ w)]
    rw [hE]
    exact contDiffWithinAt_id
  · intro p
    change ContMDiffAt IP IP ∞ H.symm p
    refine contMDiffAt_iff.mpr ⟨H.symm.continuous.continuousAt,?_⟩
    let C := chartAt F p
    have ht : C.target = univ := hw20Reduction_chartAt_target n p
    have hE : (extChartAt IP (H.symm p) ∘ H.symm ∘ (extChartAt IP p).symm) = id := by
      funext w
      change (chartAt F (H (H.symm p))) (H (H.symm (C.symm w))) = w
      simp only [H.apply_symm_apply]
      exact C.right_inv (ht.symm ▸ mem_univ w)
    rw [hE]
    exact contDiffWithinAt_id

theorem hw20ActualReductionDiffeo_mk (p : HW20MomentZero n) :
    hw20ActualReductionDiffeo n (Quotient.mk (MulAction.orbitRel Circle (HW20MomentZero n)) p) =
      hw20CPProjection n p.val :=
  hw20ActualMomentZeroQuotientHomeo_mk p

#print axioms hw20ReductionChart_transition
#print axioms hw20ReductionChartedSpace
#print axioms hw20ReductionIsManifold
#print axioms hw20ActualReductionDiffeo
#print axioms hw20ActualReductionDiffeo_mk
end CannasHarness.Smooth.Ch26HW20NativeCP

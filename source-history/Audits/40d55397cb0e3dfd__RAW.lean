import CannasHarness.Chapter26ActualSpTranslatedCayleyManifold

/-! Independently state genuine quaternionic charts, inherited topology,
and actual two-way smooth overlap identities on their exact open loci. -/
namespace CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpAtlas

open Matrix Topology Set
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "c" => spRealCoordinateLin n

theorem literal_inherited_quaternion_topology :
    (inferInstance : TopologicalSpace G) = TopologicalSpace.induced (fun Q : G => c Q.val)
      (inferInstance : TopologicalSpace (n → n → Fin 4 → ℝ)) :=
  (spActualGroup_coordinate_isInducing (n := n)).eq_induced

theorem literal_original_left_and_inverse (g Q : G) :
    (spActualLeftMulHomeo g Q).val = g.val*Q.val ∧
    ((spActualLeftMulHomeo g).symm Q).val = g.valᴴ * Q.val :=
  ⟨rfl,rfl⟩

theorem literal_original_open_source (g Q : G) :
    Q ∈ (spTranslatedCayleyChart g).source ↔ IsUnit (g.valᴴ*Q.val+1) := by
  exact spTranslatedCayleyChart_source g Q

theorem literal_original_chart_formula (g Q : G) (hu : IsUnit (g.valᴴ*Q.val+1)) :
    (spTranslatedCayleyChart g Q).val =
      c ((g.valᴴ*Q.val-1)*Ring.inverse (g.valᴴ*Q.val+1)) := by
  rw [spTranslatedCayleyChart_apply]
  exact spRealCayleyToSkew_val (g⁻¹*Q) hu

theorem literal_original_inverse_formula (g : G) (x : K)
    (hu : IsUnit (1-(c).symm x.val)) :
    let A := (c).symm x.val
    ((spTranslatedCayleyChart g).symm x).val = g.val*((1+A)*Ring.inverse (1-A)) := by
  rw [spTranslatedCayleyChart_symm_apply]
  change g.val * (spRealCayleyFromSkew x).val = _
  rw [spRealCayleyFromSkew_val x hu]
  rfl

theorem literal_overlap_original_denominator (g h : G) (x : K) :
    x ∈ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).source ↔
      IsUnit (1 - (c).symm x.val) ∧
        IsUnit ((h.valᴴ*g.val)*((actualSpIdentityCayleyChart n).symm x).val+1) :=
  spCayleyOverlap_source g h x

theorem literal_overlap_both_directions (g h : G) :
    let e := (spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  ⟨spCayleyOverlap_contDiffOn g h,spCayleyOverlap_inverse_contDiffOn g h⟩

theorem literal_selected_atlas_and_manifold (Q : G) :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    chartAt K Q = spTranslatedCayleyChart Q ∧ IsManifold (𝓘(ℝ,K)) ∞ G :=
  ⟨rfl,actualSpTranslatedCayleyManifold n⟩

#print axioms literal_inherited_quaternion_topology
#print axioms literal_original_left_and_inverse
#print axioms literal_original_open_source
#print axioms literal_original_chart_formula
#print axioms literal_original_inverse_formula
#print axioms literal_overlap_original_denominator
#print axioms literal_overlap_both_directions
#print axioms literal_selected_atlas_and_manifold

end
end CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpAtlas

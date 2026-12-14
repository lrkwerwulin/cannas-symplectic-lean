import CannasHarness.Chapter26ActualSpTranslatedCayleyCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Actual Sp(n) chart overlaps: the transition on its true open domain
is the identity Cayley forward extension after original left matrix
multiplication of the genuine inverse parametrization. Both directions
are C-infinity in the same four-real-coordinate spaces. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Matrix Topology
open scoped Matrix Quaternion Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "E" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n

/-- Coordinate readout after original left multiplication of the *same*
identity chart inverse. Smooth on the actual inverse chart domain. -/
theorem spCayleyLeftAmbientReadout_smoothAt (a : Mat) (x : K)
    (hx : x ∈ (actualSpIdentityCayleyChart n).target) :
    ContDiffAt ℝ ∞ (fun y : K => c (a * ((actualSpIdentityCayleyChart n).symm y).val)) x := by
  have hi := actualSpCayleyParametrization_smoothAt x hx
  have hf : ContDiffAt ℝ ∞ (spRealLeftCLM a)
      (c ((actualSpIdentityCayleyChart n).symm x).val) :=
    (spRealLeftCLM a).contDiff.contDiffAt
  have hc := hf.comp x hi
  change ContDiffAt ℝ ∞
    (fun y : K => spRealLeftCLM a (c ((actualSpIdentityCayleyChart n).symm y).val)) x at hc
  simpa only [spRealLeftCLM_apply,LinearEquiv.symm_apply_apply] using hc

/-- The actual translated inverse parametrization remains smooth into all
real coordinates of the original quaternion matrix. -/
theorem spTranslatedCayleyChart_inverse_smoothAt (g : G) (x : K)
    (hx : x ∈ (spTranslatedCayleyChart g).target) :
    ContDiffAt ℝ ∞ (fun y : K => c ((spTranslatedCayleyChart g).symm y).val) x := by
  rw [spTranslatedCayleyChart_target] at hx
  have h := spCayleyLeftAmbientReadout_smoothAt g.val x hx
  simpa only [spTranslatedCayleyChart_symm_apply,Submonoid.coe_mul] using h

/-- Forward extension into the actual skew coordinate model for any
translated chart; it is C-infinity near each point of the stated unit locus. -/
def spTranslatedCayleyForwardExtension (g : G) (x : E) : K :=
  spRealCayleyMinusExtension (spRealLeftCLM (g⁻¹).val x)

theorem spTranslatedCayleyForwardExtension_smoothAt (g : G) (x : E)
    (hx : IsUnit ((g⁻¹).val * (c).symm x + 1)) :
    ContDiffAt ℝ ∞ (spTranslatedCayleyForwardExtension g) x := by
  have h := spRealCayleyMinusExtension_smoothAt (spRealLeftCLM (g⁻¹).val x) (by
    simpa only [spRealLeftCLM_apply,LinearEquiv.symm_apply_apply] using hx)
  exact h.comp x (spRealLeftCLM (g⁻¹).val).contDiff.contDiffAt

theorem spTranslatedCayleyChart_eq_extension (g Q : G)
    (hQ : Q ∈ (spTranslatedCayleyChart g).source) :
    spTranslatedCayleyChart g Q = spTranslatedCayleyForwardExtension g (c Q.val) := by
  have hu := (spTranslatedCayleyChart_source g Q).mp hQ
  rw [spTranslatedCayleyChart_apply,actualSpIdentityCayleyChart_eq_extension _ hu,
    spTranslatedCayleyForwardExtension,spRealLeftCLM_apply,LinearEquiv.symm_apply_apply]
  rfl

def spCayleyOverlapMatrix (g h : G) (x : K) : Mat :=
  (h⁻¹*g).val * ((actualSpIdentityCayleyChart n).symm x).val

def spCayleyOverlapExtension (g h : G) (x : K) : K :=
  spRealCayleyMinusExtension (c (spCayleyOverlapMatrix g h x))

theorem spCayleyOverlap_source (g h : G) (x : K) :
    x ∈ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).source ↔
      x ∈ (actualSpIdentityCayleyChart n).target ∧ IsUnit (spCayleyOverlapMatrix g h x+1) := by
  rw [OpenPartialHomeomorph.trans_source]
  change (x ∈ (spTranslatedCayleyChart g).target ∧
    (spTranslatedCayleyChart g).symm x ∈ (spTranslatedCayleyChart h).source) ↔ _
  rw [spTranslatedCayleyChart_target, spTranslatedCayleyChart_source,
    spTranslatedCayleyChart_symm_apply, ← mul_assoc]
  rfl

theorem spCayleyOverlap_actual (g h : G) (x : K)
    (hx : x ∈ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).source) :
    ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)) x =
      spCayleyOverlapExtension g h x := by
  have hh := ((spCayleyOverlap_source g h x).mp hx).2
  rw [OpenPartialHomeomorph.trans_apply,spTranslatedCayleyChart_apply,
    spTranslatedCayleyChart_symm_apply,← mul_assoc]
  exact actualSpIdentityCayleyChart_eq_extension _ hh

theorem spCayleyOverlap_contDiffOn (g h : G) :
    ContDiffOn ℝ ∞ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h))
      ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).source := by
  let e := (spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)
  have he : ContDiffOn ℝ ∞ (spCayleyOverlapExtension g h) e.source := by
    intro x hx
    have hs := (spCayleyOverlap_source g h x).mp hx
    have hi : ContDiffAt ℝ ∞ (fun y : K => c (spCayleyOverlapMatrix g h y)) x :=
      spCayleyLeftAmbientReadout_smoothAt (h⁻¹*g).val x hs.1
    have ho : ContDiffAt ℝ ∞ (spRealCayleyMinusExtension (n := n))
        (c (spCayleyOverlapMatrix g h x)) :=
      spRealCayleyMinusExtension_smoothAt _ (by
        rw [LinearEquiv.symm_apply_apply]
        exact hs.2)
    exact (ho.comp x hi).contDiffWithinAt
  exact he.congr (fun x hx => spCayleyOverlap_actual g h x hx)

theorem spCayleyOverlap_inverse_contDiffOn (g h : G) :
    ContDiffOn ℝ ∞ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).symm
      ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).target := by
  change ContDiffOn ℝ ∞ ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).symm
    ((spTranslatedCayleyChart g).symm.trans (spTranslatedCayleyChart h)).symm.source
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  exact spCayleyOverlap_contDiffOn h g

theorem actualSpTranslatedCayleyManifold (m : Type*) [Fintype m] [DecidableEq m] :
    letI : ChartedSpace (spRealSkewModel m) (unitary (Matrix m m ℍ[ℝ])) :=
      actualSpTranslatedCayleyAtlas m
    IsManifold (𝓘(ℝ,spRealSkewModel m)) ∞ (unitary (Matrix m m ℍ[ℝ])) := by
  letI : ChartedSpace (spRealSkewModel m) (unitary (Matrix m m ℍ[ℝ])) :=
    actualSpTranslatedCayleyAtlas m
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (spTranslatedCayleyChart (n := m)) at he
  change e' ∈ Set.range (spTranslatedCayleyChart (n := m)) at he'
  obtain ⟨g,rfl⟩ := he
  obtain ⟨h,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using spCayleyOverlap_contDiffOn g h

#print axioms spTranslatedCayleyChart_inverse_smoothAt
#print axioms spTranslatedCayleyForwardExtension_smoothAt
#print axioms spTranslatedCayleyChart_eq_extension
#print axioms spCayleyOverlap_source
#print axioms spCayleyOverlap_actual
#print axioms spCayleyOverlap_contDiffOn
#print axioms spCayleyOverlap_inverse_contDiffOn
#print axioms actualSpTranslatedCayleyManifold

end
end CannasHarness.Smooth.Ch26CompactSymplectic

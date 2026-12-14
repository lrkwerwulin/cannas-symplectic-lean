import CannasHarness.Chapter16ActualProjectiveUnitaryNormal
import CannasHarness.Chapter16ActualProjectiveInverseTangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A genuine complex linear automorphism descends to the same ordinary
projective quotient. Its local expression is the actual ratio on the
intersection of a source pivot and the inverse image of a target pivot. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveLinearHyperplane

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas Ch16HW12Log

variable {d : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "IC" => fun d : ℕ => 𝓘(ℂ,V d)
local notation "IR" => fun d : ℕ => 𝓘(ℝ,V d)

def actualProjectiveLinearNonzeroMap {m : ℕ} (L : V m ≃L[ℂ] V m) (z : NonzeroVector m) :
    NonzeroVector m :=
  ⟨L z.val,fun h => z.property (L.injective (h.trans (map_zero L).symm))⟩

private theorem actualProjectiveMap_respects
    (L : V (d+1) ≃L[ℂ] V (d+1)) (z w : NonzeroVector (d+1))
    (h : letI := complexNonzeroAction (ordinaryWeights (d+1))
         MulAction.orbitRel ℂˣ (NonzeroVector (d+1)) z w) :
    complexQuotientMk (ordinaryWeights (d+1)) (actualProjectiveLinearNonzeroMap L z) =
      complexQuotientMk (ordinaryWeights (d+1)) (actualProjectiveLinearNonzeroMap L w) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  obtain ⟨c,hc⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : c.val • w.val = z.val := by
    funext k
    have ht := congrFun (congrArg Subtype.val hc) k
    change c.val ^ 1 * w.val k = z.val k at ht
    change c.val * w.val k = z.val k
    simpa only [pow_one] using ht
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨c,Subtype.ext (funext (fun k => ?_))⟩
  change c.val ^ 1 * (L w.val k) = L z.val k
  rw [pow_one]
  exact congrFun ((map_smul L c.val w.val).symm.trans (congrArg L he)) k

def actualProjectiveLinearMap (L : V (d+1) ≃L[ℂ] V (d+1)) : Q d → Q d := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  exact Quotient.lift (fun z => complexQuotientMk (ordinaryWeights (d+1))
    (actualProjectiveLinearNonzeroMap L z)) (actualProjectiveMap_respects L)

@[simp] theorem actualProjectiveLinearMap_mk (L : V (d+1) ≃L[ℂ] V (d+1))
    (z : NonzeroVector (d+1)) :
    actualProjectiveLinearMap L (complexQuotientMk (ordinaryWeights (d+1)) z) =
      complexQuotientMk (ordinaryWeights (d+1)) (actualProjectiveLinearNonzeroMap L z) := rfl

theorem actualProjectiveLinearMap_continuous (L : V (d+1) ≃L[ℂ] V (d+1)) :
    Continuous (actualProjectiveLinearMap L) := by
  have hL : Continuous (actualProjectiveLinearNonzeroMap L) :=
    (L.continuous.comp continuous_subtype_val).subtype_mk _
  exact ((show Continuous (complexQuotientMk (ordinaryWeights (d+1))) from continuous_quot_mk).comp
    hL).quotient_lift (actualProjectiveMap_respects L)

theorem actualProjectiveLinearMap_symm_apply (L : V (d+1) ≃L[ℂ] V (d+1)) (q : Q d) :
    actualProjectiveLinearMap L.symm (actualProjectiveLinearMap L q) = q := by
  refine Quotient.inductionOn q (fun z => ?_)
  change actualProjectiveLinearMap L.symm (actualProjectiveLinearMap L
    (complexQuotientMk (ordinaryWeights (d+1)) z)) = complexQuotientMk (ordinaryWeights (d+1)) z
  rw [actualProjectiveLinearMap_mk, actualProjectiveLinearMap_mk]
  exact congrArg (complexQuotientMk (ordinaryWeights (d+1))) (Subtype.ext (L.symm_apply_apply z.val))

def actualProjectiveLinearHomeomorph (L : V (d+1) ≃L[ℂ] V (d+1)) : Q d ≃ₜ Q d where
  toFun := actualProjectiveLinearMap L
  invFun := actualProjectiveLinearMap L.symm
  left_inv := actualProjectiveLinearMap_symm_apply L
  right_inv := actualProjectiveLinearMap_symm_apply L.symm
  continuous_toFun := actualProjectiveLinearMap_continuous L
  continuous_invFun := actualProjectiveLinearMap_continuous L.symm

def ordinaryProjectiveNormalizedRep (i : Fin (d+1)) (z : V d) : NonzeroVector (d+1) :=
  sliceVector i ((ordinaryModelEquiv i).symm z)

theorem ordinaryProjectiveNormalizedRep_mk (i : Fin (d+1)) (z : V d) :
    (ordinaryStdChart i).symm z =
      complexQuotientMk (ordinaryWeights (d+1)) (ordinaryProjectiveNormalizedRep i z) := rfl

@[simp] theorem ordinaryProjectiveNormalizedRep_pivot (i : Fin (d+1)) (z : V d) :
    (ordinaryProjectiveNormalizedRep i z).val i = 1 := sliceVector_pivot _ _

@[simp] theorem ordinaryProjectiveNormalizedRep_transverse (i : Fin (d+1)) (z : V d) (k : Fin d) :
    (ordinaryProjectiveNormalizedRep i z).val (i.succAbove k) = z k := by
  unfold ordinaryProjectiveNormalizedRep
  rw [sliceVector_transverse i _ _ (Fin.succAbove_ne _ _)]
  change z ((ordinarySkipPivot i).symm (ordinarySkipPivot i k)) = z k
  rw [Equiv.symm_apply_apply]

def actualProjectiveComplexCoordinate (k : Fin d) : V d →L[ℂ] ℂ where
  toFun f := f k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply k

def ordinaryProjectiveNormalizedRepJet (i : Fin (d+1)) : V d →L[ℂ] V (d+1) :=
  ContinuousLinearMap.pi (fun j => if h : j = i then 0
    else actualProjectiveComplexCoordinate ((ordinarySkipPivot i).symm ⟨j,h⟩))

@[simp] theorem ordinaryProjectiveNormalizedRepJet_pivot (i : Fin (d+1)) (z : V d) :
    ordinaryProjectiveNormalizedRepJet i z i = 0 := by
  simp [ordinaryProjectiveNormalizedRepJet,ContinuousLinearMap.pi_apply]

@[simp] theorem ordinaryProjectiveNormalizedRepJet_transverse (i : Fin (d+1)) (z : V d) (k : Fin d) :
    ordinaryProjectiveNormalizedRepJet i z (i.succAbove k) = z k := by
  rw [ordinaryProjectiveNormalizedRepJet, ContinuousLinearMap.pi_apply, dif_neg (Fin.succAbove_ne _ _)]
  change z ((ordinarySkipPivot i).symm (ordinarySkipPivot i k)) = z k
  rw [Equiv.symm_apply_apply]

theorem ordinaryProjectiveNormalizedRep_affine (i : Fin (d+1)) (z : V d) :
    (ordinaryProjectiveNormalizedRep i z).val =
      ordinaryProjectiveNormalizedRepJet i z + Pi.single i 1 := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with hij | ⟨k,hk⟩
  · subst j
    change _ = ordinaryProjectiveNormalizedRepJet i z i + (Pi.single i 1 : V (d+1)) i
    simp
  · subst j
    change _ = ordinaryProjectiveNormalizedRepJet i z (i.succAbove k) + (Pi.single i 1 : V (d+1)) (i.succAbove k)
    simp

theorem ordinaryProjectiveNormalizedRep_val_smooth (i : Fin (d+1)) :
    ContDiff ℂ ω (fun z : V d => (ordinaryProjectiveNormalizedRep i z).val) := by
  rw [show (fun z : V d => (ordinaryProjectiveNormalizedRep i z).val) =
    (fun z => ordinaryProjectiveNormalizedRepJet i z + Pi.single i 1) from
      funext (ordinaryProjectiveNormalizedRep_affine i)]
  exact (ordinaryProjectiveNormalizedRepJet i).contDiff.add contDiff_const

theorem ordinaryProjectiveNormalizedRep_val_hasFDerivAt (i : Fin (d+1)) (z : V d) :
    HasFDerivAt (fun y : V d => (ordinaryProjectiveNormalizedRep i y).val)
      (ordinaryProjectiveNormalizedRepJet i) z := by
  simpa only [ordinaryProjectiveNormalizedRep_affine] using
    (ordinaryProjectiveNormalizedRepJet i).hasFDerivAt.add_const (Pi.single i (1 : ℂ))

def actualProjectiveLinearChartDomain (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) : Set (V d) :=
  {z | L (ordinaryProjectiveNormalizedRep i z).val j ≠ 0}

def actualProjectiveLinearChart (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) (z : V d) : V d :=
  fun k => L (ordinaryProjectiveNormalizedRep i z).val (j.succAbove k) /
    L (ordinaryProjectiveNormalizedRep i z).val j

theorem actualProjectiveLinearChartDomain_open (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) : IsOpen (actualProjectiveLinearChartDomain L i j) :=
  isOpen_ne_fun (((continuous_apply j).comp L.continuous).comp
    (ordinaryProjectiveNormalizedRep_val_smooth i).continuous) continuous_const

theorem actualProjectiveLinearChart_domain_iff (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) (z : V d) :
    z ∈ actualProjectiveLinearChartDomain L i j ↔
      actualProjectiveLinearMap L ((ordinaryStdChart i).symm z) ∈ (ordinaryStdChart j).source := by
  rw [ordinaryProjectiveNormalizedRep_mk,actualProjectiveLinearMap_mk,
    ordinaryStdChart_source,mem_coordinatePatch_mk_iff]
  rfl

theorem actualProjectiveLinearChart_contDiffAt (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) (z : V d) (hz : z ∈ actualProjectiveLinearChartDomain L i j) :
    ContDiffAt ℂ ω (actualProjectiveLinearChart L i j) z := by
  have hL : ContDiff ℂ ω (fun y : V d => L (ordinaryProjectiveNormalizedRep i y).val) :=
    L.toContinuousLinearMap.contDiff.comp (ordinaryProjectiveNormalizedRep_val_smooth i)
  have hc (k : Fin (d+1)) :
      ContDiffAt ℂ ω (fun y : V d => L (ordinaryProjectiveNormalizedRep i y).val k) z :=
    ((actualProjectiveComplexCoordinate k).contDiff.comp hL).contDiffAt
  exact contDiffAt_pi.mpr (fun k => (hc (j.succAbove k)).div (hc j) hz)

theorem actualProjectiveLinearChart_inverse_eq (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) (z : V d) (hz : z ∈ actualProjectiveLinearChartDomain L i j) :
    (ordinaryStdChart j).symm (actualProjectiveLinearChart L i j z) =
      actualProjectiveLinearMap L ((ordinaryStdChart i).symm z) := by
  have ht := (actualProjectiveLinearChart_domain_iff L i j z).mp hz
  have he : ordinaryStdChart j (actualProjectiveLinearMap L ((ordinaryStdChart i).symm z)) =
    actualProjectiveLinearChart L i j z := by
    rw [ordinaryProjectiveNormalizedRep_mk,actualProjectiveLinearMap_mk]
    funext k
    exact ordinaryStdChart_mk j (actualProjectiveLinearNonzeroMap L (ordinaryProjectiveNormalizedRep i z)) hz k
  rw [← he,(ordinaryStdChart j).left_inv ht]

theorem actualProjectiveLinearMap_localExpr (L : V (d+1) ≃L[ℂ] V (d+1))
    (i j : Fin (d+1)) (q : Q d)
    (hi : q ∈ (ordinaryStdChart i).source)
    (hj : actualProjectiveLinearMap L q ∈ (ordinaryStdChart j).source) :
    actualProjectiveLinearMap L =ᶠ[𝓝 q] fun p => (ordinaryStdChart j).symm
      (actualProjectiveLinearChart L i j (ordinaryStdChart i p)) := by
  filter_upwards [(ordinaryStdChart i).open_source.mem_nhds hi,
    (((ordinaryStdChart j).open_source).preimage (actualProjectiveLinearMap_continuous L)).mem_nhds hj]
    with p hp htp
  change actualProjectiveLinearMap L p ∈ (ordinaryStdChart j).source at htp
  have hz : ordinaryStdChart i p ∈ actualProjectiveLinearChartDomain L i j := by
    rw [actualProjectiveLinearChart_domain_iff,(ordinaryStdChart i).left_inv hp]
    exact htp
  have h := actualProjectiveLinearChart_inverse_eq L i j _ hz
  rw [(ordinaryStdChart i).left_inv hp] at h
  exact h.symm

@[reducible] local instance instLinearProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n

local instance (n : ℕ) : IsManifold (IC n) ω (Q n) := actualOrdinaryProjective_isManifold n
local instance (n : ℕ) : IsManifold (IR (n+1)) ∞ (Q (n+1)) := hw12Projective_same_atlas_isManifold_real n

theorem actualProjectiveLinearMap_analytic (L : V (d+1) ≃L[ℂ] V (d+1)) :
    ContMDiff (IC d) (IC d) ω (actualProjectiveLinearMap L) := by
  intro q
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  obtain ⟨j,hj⟩ := ordinaryStdChart_covers (actualProjectiveLinearMap L q)
  let e := ordinaryStdChart i
  let E := ordinaryStdChart j
  have he : e ∈ maximalAtlas (IC d) ω (Q d) := subset_maximalAtlas (mem_range_self i)
  have hE : E ∈ maximalAtlas (IC d) ω (Q d) := subset_maximalAtlas (mem_range_self j)
  have hh : e q ∈ actualProjectiveLinearChartDomain L i j := by
    rw [actualProjectiveLinearChart_domain_iff,e.left_inv hi]
    exact hj
  have ht : actualProjectiveLinearChart L i j (e q) ∈ E.target := by
    change _ ∈ (ordinaryStdChart j).target
    rw [ordinaryStdChart_target]
    exact mem_univ _
  exact ((contMDiffAt_symm_of_mem_maximalAtlas hE ht).comp q
    ((actualProjectiveLinearChart_contDiffAt L i j _ hh).contMDiffAt.comp q
      (contMDiffAt_of_mem_maximalAtlas he hi))).congr_of_eventuallyEq
    (actualProjectiveLinearMap_localExpr L i j q hi hj)

theorem actualProjectiveLinearMap_real_smooth (L : V (d+1+1) ≃L[ℂ] V (d+1+1)) :
    ContMDiff (IR (d+1)) (IR (d+1)) ∞ (actualProjectiveLinearMap L) := by
  intro q
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  obtain ⟨j,hj⟩ := ordinaryStdChart_covers (actualProjectiveLinearMap L q)
  let e := ordinaryStdChart i
  let E := ordinaryStdChart j
  have he : e ∈ maximalAtlas (IR (d+1)) ∞ (Q (d+1)) := subset_maximalAtlas (mem_range_self i)
  have hh : e q ∈ actualProjectiveLinearChartDomain L i j := by
    rw [actualProjectiveLinearChart_domain_iff,e.left_inv hi]
    exact hj
  have hSD : ContDiffAt ℂ ∞ (actualProjectiveLinearChart L i j) (e q) :=
    (actualProjectiveLinearChart_contDiffAt L i j _ hh).of_le le_top
  have hRD : ContDiffAt ℝ ∞ (actualProjectiveLinearChart L i j) (e q) := hSD.restrict_scalars ℝ
  have hE := (hw12ActualProjectivePivot_inverse_contMDiff j).contMDiffAt
    (x := actualProjectiveLinearChart L i j (e q))
  exact (hE.comp q (hRD.contMDiffAt.comp q
    (contMDiffAt_of_mem_maximalAtlas he hi))).congr_of_eventuallyEq
    (actualProjectiveLinearMap_localExpr L i j q hi hj)

#print axioms actualProjectiveLinearMap
#print axioms actualProjectiveLinearHomeomorph
#print axioms ordinaryProjectiveNormalizedRepJet_transverse
#print axioms ordinaryProjectiveNormalizedRep_affine
#print axioms ordinaryProjectiveNormalizedRep_val_hasFDerivAt
#print axioms actualProjectiveLinearChartDomain_open
#print axioms actualProjectiveLinearChart_domain_iff
#print axioms actualProjectiveLinearChart_contDiffAt
#print axioms actualProjectiveLinearChart_inverse_eq
#print axioms actualProjectiveLinearMap_analytic
#print axioms actualProjectiveLinearMap_real_smooth
end CannasHarness.Ch16ProjectiveLinearHyperplane

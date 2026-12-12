import CannasHarness.Chapter26ActualHW20NativeCPProjection
import CannasHarness.Chapter26ActualHW20RoundRestriction
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Quotient

/-!
# The literal original zero-level circle quotient and native CP

The equivalence uses the genuine inherited topology on the actual
zero level of the printed scalar moment map, its literal complex
phase multiplication, and the previously accepted CP topology.
The descended map agrees with the true ambient homogeneous projection.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "P" => HW20NativeCP n
local notation "IP" => 𝓘(ℝ,HW20CPModel n)
local notation "IE" => 𝓘(ℝ,E)

abbrev HW20MomentZero (n : ℕ) :=
  {z : EuclideanSpace ℂ (Fin (n+1)) // bookRoundMoment n z = 0}

/-- Exact equality of the two literal subspaces of the original
ambient vector space; the map has unchanged ambient coordinates. -/
def hw20MomentZeroSphere (n : ℕ) : HW20MomentZero n ≃ₜ BookRoundSphere n :=
  Homeomorph.setCongr (Set.ext (bookRoundMoment_zero_iff n))

private theorem hw20MomentZero_norm (p : HW20MomentZero n) : ‖p.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ((bookRoundMoment_zero_iff n p.val).mp p.property)

private theorem hw20MomentZero_ne_zero (p : HW20MomentZero n) : p.val ≠ 0 :=
  norm_ne_zero_iff.mp ((hw20MomentZero_norm p).symm ▸ one_ne_zero)

private theorem hw20MomentZero_phase_mem (g : Circle) (p : HW20MomentZero n) :
    bookRoundMoment n ((g : ℂ) • p.val) = 0 := by
  apply (bookRoundMoment_zero_iff n _).mpr
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_smul,g.norm_coe,one_mul,hw20MomentZero_norm]

/-- Literal complex multiplication on the actual zero-level subtype. -/
scoped instance hw20MomentZeroCircleAction (n : ℕ) : MulAction Circle (HW20MomentZero n) where
  smul g p := ⟨(g : ℂ) • p.val,hw20MomentZero_phase_mem g p⟩
  one_smul p := Subtype.ext (by change ((1 : Circle) : ℂ) • p.val = p.val; rw [Circle.coe_one,one_smul])
  mul_smul g h p := Subtype.ext (by
    change (((g*h : Circle) : ℂ) • p.val) = (g : ℂ) • ((h : ℂ) • p.val)
    rw [Circle.coe_mul,mul_smul])

def hw20MomentZeroProjection (n : ℕ) (p : HW20MomentZero n) : HW20NativeCP n :=
  hw20CPProjection n p.val

theorem hw20MomentZeroProjection_continuous (n : ℕ) : Continuous (hw20MomentZeroProjection n) :=
  (hw20CPProjection_contMDiffOn n).continuousOn.comp_continuous continuous_subtype_val
    (fun p => hw20MomentZero_ne_zero p)

/-- The true homogeneous projection is onto even on the actual zero
level: radial normalization is by a positive real scalar. -/
theorem hw20MomentZeroProjection_surjective (n : ℕ) :
    Function.Surjective (hw20MomentZeroProjection n) := by
  intro p
  obtain ⟨i,hi⟩ := hw20CP_pivot_exists p
  let z := hw20CPLocalSection i 1 p
  have hz : z ≠ 0 := hw20CPLocalSection_ne_zero i 1 one_ne_zero p
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hC : ‖c • z‖ = 1 := by
    change ‖((‖z‖ : ℂ)⁻¹ : ℂ) • z‖ = 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let x : HW20MomentZero n :=
    ⟨c • z,(bookRoundMoment_zero_iff n _).mpr (mem_sphere_zero_iff_norm.mpr hC)⟩
  refine ⟨x,?_⟩
  change hw20CPProjection n (c • z) = p
  rw [hw20CPProjection_nonzero _ (smul_ne_zero hc hz),hw20CPRay_smul c hc z hz,
    ← hw20CPProjection_nonzero z hz]
  exact hw20CPLocalSection_right i 1 one_ne_zero p hi

/-- Exact equality of fibers with actual orbits. The scalar relating
two radius-one representatives is proved to have norm one. -/
theorem hw20MomentZeroProjection_fiber (p q : HW20MomentZero n) :
    hw20MomentZeroProjection n p = hw20MomentZeroProjection n q ↔
      ∃ g : Circle, g • q = p := by
  change hw20CPProjection n p.val = hw20CPProjection n q.val ↔ _
  rw [hw20CPProjection_nonzero _ (hw20MomentZero_ne_zero p),
    hw20CPProjection_nonzero _ (hw20MomentZero_ne_zero q)]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    have he : c • q.val = p.val :=
      (hw20CPRawEquiv n).injective ((map_smul (hw20CPRawEquiv n) c q.val).trans hc)
    have hn : ‖c‖ = 1 := by
      simpa only [norm_smul,hw20MomentZero_norm q,hw20MomentZero_norm p,mul_one] using
        congrArg norm he
    exact ⟨⟨c,mem_sphere_zero_iff_norm.mpr hn⟩,Subtype.ext he⟩
  · rintro ⟨g,hg⟩
    have h : (g : ℂ) • q.val = p.val := congrArg Subtype.val hg
    have hh : hw20CPProjection n ((g : ℂ) • q.val) = hw20CPProjection n q.val := by
      rw [hw20CPProjection_nonzero _ (smul_ne_zero g.coe_ne_zero (hw20MomentZero_ne_zero q)),
        hw20CPProjection_nonzero _ (hw20MomentZero_ne_zero q),
        hw20CPRay_smul _ g.coe_ne_zero _ (hw20MomentZero_ne_zero q)]
    rw [h,hw20CPProjection_nonzero _ (hw20MomentZero_ne_zero p),
      hw20CPProjection_nonzero _ (hw20MomentZero_ne_zero q)] at hh
    exact hh

private theorem hw20MomentZero_compact (m : ℕ) : CompactSpace (HW20MomentZero m) := by
  let V := EuclideanSpace ℂ (Fin (m+1))
  have hs : {z : V | bookRoundMoment m z = 0} = sphere (0 : V) 1 :=
    Set.ext (bookRoundMoment_zero_iff m)
  exact isCompact_iff_compactSpace.mp
    ((congrArg (fun s : Set V => IsCompact s) hs).mpr (isCompact_sphere (0 : V) 1))

private theorem hw20NativeCP_t2 (n : ℕ) : T2Space (HW20NativeCP n) :=
  (homework16_4_oneOutlier_projectiveHomeomorph (0 : Fin (n+1)) 1 0 one_ne_zero).isEmbedding.t2Space

theorem hw20MomentZeroProjection_isQuotientMap (n : ℕ) : IsQuotientMap (hw20MomentZeroProjection n) := by
  letI := hw20MomentZero_compact n
  letI := hw20NativeCP_t2 n
  exact IsQuotientMap.of_surjective_continuous (hw20MomentZeroProjection_surjective n)
    (hw20MomentZeroProjection_continuous n)

private theorem hw20MomentZero_exact_orbitRel (n : ℕ) (p q : HW20MomentZero n) :
    MulAction.orbitRel Circle (HW20MomentZero n) p q ↔
      Setoid.ker (hw20MomentZeroProjection n) p q :=
  (hw20MomentZeroProjection_fiber p q).symm

/-- Actual topological quotient of the printed zero level by the
printed circle action, on the exact projectivization used for FS. -/
def hw20ActualMomentZeroQuotientHomeo (n : ℕ) :
    MulAction.orbitRel.Quotient Circle (HW20MomentZero n) ≃ₜ HW20NativeCP n := by
  let f : C(HW20MomentZero n, HW20NativeCP n) :=
    ⟨hw20MomentZeroProjection n,hw20MomentZeroProjection_continuous n⟩
  have hf : IsQuotientMap f := hw20MomentZeroProjection_isQuotientMap n
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker f)
    (hw20MomentZero_exact_orbitRel n)).trans (IsQuotientMap.homeomorph (f := f) hf)

theorem hw20ActualMomentZeroQuotientHomeo_mk (p : HW20MomentZero n) :
    hw20ActualMomentZeroQuotientHomeo n (Quotient.mk (MulAction.orbitRel Circle (HW20MomentZero n)) p) =
      hw20CPProjection n p.val := rfl

#print axioms hw20MomentZeroSphere
#print axioms hw20MomentZeroProjection_fiber
#print axioms hw20MomentZeroProjection_surjective
#print axioms hw20MomentZeroProjection_isQuotientMap
#print axioms hw20ActualMomentZeroQuotientHomeo_mk
end CannasHarness.Smooth.Ch26HW20NativeCP

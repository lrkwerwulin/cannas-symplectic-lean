import CannasHarness.Chapter21ActualHW16ProjectiveAffineAtlas
import CannasHarness.Chapter26ActualHW20DehomogJet
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The original Euclidean pivot coordinates on the accepted native CP atlas

No duplicate projective topology or manifold is introduced. The old
chart indexed by a fixed complement and the book's Euclidean affine
chart are identified by an exact linear reindexing at each pivot.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter IsManifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16

abbrev HW20NativeCP (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)
abbrev HW20CPModel (n : ℕ) := hw16ProjectiveModel (0 : Fin (n+1))

/-- Use the exact previously validated stock quotient atlas. -/
scoped instance hw20CPChartedSpace (n : ℕ) : ChartedSpace (HW20CPModel n) (HW20NativeCP n) :=
  hw16ProjectiveAffineChartedSpace (0 : Fin (n+1))

scoped instance hw20CPIsManifold (n : ℕ) : IsManifold 𝓘(ℝ,HW20CPModel n) ∞ (HW20NativeCP n) :=
  hw16ProjectiveAffine_isManifold (0 : Fin (n+1))

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IA" => 𝓘(ℝ,A)

private def hw20CPReindexMap (i : N) (j : Fin n) : {k : N // k ≠ (0 : N)} :=
  ⟨(Equiv.swap 0 i).symm (i.succAbove j),fun h => (Fin.succAbove_ne i j)
    (by simpa [Equiv.apply_symm_apply] using congrArg (Equiv.swap 0 i) h)⟩

private theorem hw20CPReindexMap_bijective (i : N) : Bijective (hw20CPReindexMap i) := by
  constructor
  · intro u v h
    exact Fin.succAbove_right_injective ((Equiv.swap 0 i).symm.injective
      (congrArg Subtype.val h))
  · intro k
    have hk : Equiv.swap 0 i k.val ≠ i := fun h =>
      k.property ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm))
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hk
    exact ⟨j,Subtype.ext (by simpa [hw20CPReindexMap] using congrArg (Equiv.swap 0 i).symm hj)⟩

/-- The actual permutation from a pivot-deleted book coordinate to
the common complements of the exact existing quotient charts. -/
def hw20CPReindex (i : N) : Fin n ≃ {k : N // k ≠ (0 : N)} :=
  Equiv.ofBijective (hw20CPReindexMap i) (hw20CPReindexMap_bijective i)

theorem hw20CPReindex_swap (i : N) (j : Fin n) :
    Equiv.swap 0 i (hw20CPReindex i j).val = i.succAbove j :=
  (Equiv.swap 0 i).apply_symm_apply (i.succAbove j)

def hw20CPReindexLin (i : N) : F ≃L[ℂ] A :=
  let e := hw20CPReindex i
  let L : F ≃L[ℂ] (Fin n → ℂ) :=
    { toFun := fun w j => w (e j)
      invFun := fun w j => w (e.symm j)
      left_inv := fun w => funext (fun j => congrArg w (e.apply_symm_apply j))
      right_inv := fun w => funext (fun j => congrArg w (e.symm_apply_apply j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      continuous_toFun := continuous_pi (fun _ => continuous_apply _)
      continuous_invFun := continuous_pi (fun _ => continuous_apply _) }
  L.trans (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm

theorem hw20CPReindexLin_apply (i : N) (w : F) (j : Fin n) :
    hw20CPReindexLin i w j = w (hw20CPReindex i j) := rfl

/-- The actual open pivot chart on the *same* projectivization, expressed
in the Euclidean coordinates used for the original local FS proof. -/
def hw20CPAffine (i : N) : OpenPartialHomeomorph P A :=
  (hw16ProjectiveAffineChart 0 i).trans (hw20CPReindexLin i).toHomeomorph.toOpenPartialHomeomorph

theorem hw20CPAffine_source (i : N) : (hw20CPAffine i).source = (hw16ProjectivePivot i : Set P) := by
  simp [hw20CPAffine,hw16ProjectiveAffineChart]

theorem hw20CPAffine_target (i : N) : (hw20CPAffine i).target = (univ : Set A) := by
  simp [hw20CPAffine,hw16ProjectiveAffineChart]

theorem hw20CP_pivot_exists (p : P) : ∃ i : N, p ∈ (hw20CPAffine i).source := by
  obtain ⟨i,hi⟩ := hw16ProjectivePivot_exists p
  exact ⟨i,(hw20CPAffine_source i).symm ▸ hi⟩

private theorem hw20OldChart_mem_maxAtlas (i : N) :
    hw16ProjectiveAffineChart 0 i ∈ maximalAtlas IP ∞ P :=
  IsManifold.subset_maximalAtlas (I := IP) (n := ∞) ⟨i,rfl⟩

theorem hw20CPAffine_contMDiffAt (i : N) (p : P) (hp : p ∈ (hw20CPAffine i).source) :
    ContMDiffAt IP IA ∞ (hw20CPAffine i) p := by
  have hp₀ : p ∈ (hw16ProjectiveAffineChart 0 i).source := by
    rwa [hw20CPAffine_source] at hp
  have he := contMDiffAt_of_mem_maximalAtlas (hw20OldChart_mem_maxAtlas i) hp₀
  have hl : ContMDiffAt IP IA ∞ (hw20CPReindexLin i) (hw16ProjectiveAffineChart 0 i p) :=
    ((hw20CPReindexLin i).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt
  exact hl.comp p he

theorem hw20CPAffine_symm_contMDiff (i : N) : ContMDiff IA IP ∞ (hw20CPAffine i).symm := by
  intro w
  have hw : (hw20CPReindexLin i).symm w ∈ (hw16ProjectiveAffineChart 0 i).target := mem_univ _
  have he := contMDiffAt_symm_of_mem_maximalAtlas (hw20OldChart_mem_maxAtlas i) hw
  have hl : ContMDiffAt IA IP ∞ (hw20CPReindexLin i).symm w :=
    ((hw20CPReindexLin i).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt
  exact he.comp w hl

def hw20CPRawEquiv (n : ℕ) : EuclideanSpace ℂ (Fin (n+1)) ≃L[ℂ] (Fin (n+1) → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => ℂ)

def hw20CPRay (z : E) (hz : z ≠ 0) : P :=
  Projectivization.mk ℂ (hw20CPRawEquiv n z) (fun h =>
    hz ((hw20CPRawEquiv n).injective (h.trans (map_zero (hw20CPRawEquiv n)).symm)))

theorem hw20CPAffine_ray_source (i : N) (z : E) (hz : z ≠ 0) :
    hw20CPRay z hz ∈ (hw20CPAffine i).source ↔ z i ≠ 0 := by
  rw [hw20CPAffine_source,hw20CPRay]
  exact hw16ProjectivePivot_mk i _ _

/-- Literal quotient ratios match the already proved original
dehomogenization, including all pivots and all homogeneous representatives. -/
theorem hw20CPAffine_ray (i : N) (z : E) (hz : z ≠ 0) :
    hw20CPAffine i (hw20CPRay z hz) = bookDehomog i z := by
  change hw20CPReindexLin i (hw16ProjectiveAffineCoordinate 0 i (hw20CPRay z hz)) = _
  unfold hw20CPRay
  rw [hw16ProjectiveAffineCoordinate_mk]
  apply WithLp.ofLp_injective
  funext j
  change hw20CPReindexLin i (hw16ProjectiveAffineRead 0 i (hw20CPRawEquiv n z)) j =
    bookDehomog i z j
  rw [hw20CPReindexLin_apply,bookDehomog_apply]
  simp only [hw16ProjectiveAffineRead,hw20CPReindex_swap]
  rfl

/-- Actual projective-chart right inverse, normalized at the pivot,
in the original Euclidean vector space (not a substitute projective type). -/
def hw20CPRepresentative (i : N) (w : A) : E :=
  (hw20CPRawEquiv n).symm (hw16ProjectiveAffineVector 0 i ((hw20CPReindexLin i).symm w))

theorem hw20CPRepresentative_pivot (i : N) (w : A) : hw20CPRepresentative i w i = 1 :=
  hw16ProjectiveAffineVector_pivot 0 i _

theorem hw20CPRepresentative_ne_zero (i : N) (w : A) : hw20CPRepresentative i w ≠ 0 := by
  intro h
  have hp := hw20CPRepresentative_pivot i w
  rw [h] at hp
  exact zero_ne_one hp

theorem hw20CPRepresentative_smooth (i : N) : ContDiff ℝ ∞ (hw20CPRepresentative i) := by
  have ha : ContDiff ℝ ∞ ((hw20CPReindexLin i).symm : A → F) :=
    ((hw20CPReindexLin i).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hb : ContDiff ℝ ∞ ((hw20CPRawEquiv n).symm : (N → ℂ) → E) :=
    ((hw20CPRawEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  exact hb.comp ((hw16ProjectiveAffineVector_smooth 0 i).comp ha)

theorem hw20CPRay_representative (i : N) (w : A) :
    hw20CPRay (hw20CPRepresentative i w) (hw20CPRepresentative_ne_zero i w) =
      (hw20CPAffine i).symm w := by
  change Projectivization.mk ℂ ((hw20CPRawEquiv n) ((hw20CPRawEquiv n).symm _)) _ =
    Projectivization.mk ℂ (hw16ProjectiveAffineVector 0 i ((hw20CPReindexLin i).symm w)) _
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by rw [ContinuousLinearEquiv.apply_symm_apply,one_smul]⟩

theorem hw20CPRepresentative_dehomog (i : N) (z : E) (hi : z i ≠ 0) :
    hw20CPRepresentative i (bookDehomog i z) = (z i)⁻¹ • z := by
  have hz : z ≠ 0 := fun h => hi (congrArg (fun v : E => v i) h)
  have hb := hw20CPAffine_ray i z hz
  change hw20CPReindexLin i (hw16ProjectiveAffineRead 0 i (hw20CPRawEquiv n z)) =
    bookDehomog i z at hb
  have he := congrArg (hw20CPReindexLin i).symm hb
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  have hi' : (hw20CPRawEquiv n z) i ≠ 0 := hi
  unfold hw20CPRepresentative
  rw [← he,hw16ProjectiveAffineVector_read _ _ _ hi']
  simp only [map_smul,ContinuousLinearEquiv.symm_apply_apply]
  rfl

#print axioms hw20CPAffine_contMDiffAt
#print axioms hw20CPAffine_symm_contMDiff
#print axioms hw20CPAffine_ray
#print axioms hw20CPRay_representative
#print axioms hw20CPRepresentative_smooth
#print axioms hw20CPRepresentative_dehomog
end CannasHarness.Smooth.Ch26HW20NativeCP

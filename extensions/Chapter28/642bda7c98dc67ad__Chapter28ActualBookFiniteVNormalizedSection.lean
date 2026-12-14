import CannasHarness.Chapter28ActualBookFiniteVOtherHullHeight
import CannasHarness.Chapter28ActualBookPhysicalRadialDirections
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteVNormalizedSection
open CannasHarness.Chapter28ActualBookPhysicalRadialDirections

variable {n : ℕ}
local notation "V" => ((Fin n → ℝ) →L[ℝ] ℝ)

/-- Normalize the true displacement from q by the actual positive
support reading, not by a coordinate from a given H presentation. -/
def actualBookFiniteVNormalize (q : V) (h : V →L[ℝ] ℝ) (x : V) : V :=
  (h (x-q))⁻¹ • (x-q)

/-- The base is the exact convex hull of the *original* noncentral
generators after recovery of their actual radial normalization. -/
def actualBookFiniteVNormalizedSection (X : Set V) (q : V) (h : V →L[ℝ] ℝ) : Set V :=
  convexHull ℝ (actualBookFiniteVNormalize q h '' (X\{q}))

local notation "N" => actualBookFiniteVNormalize
local notation "T" => actualBookFiniteVNormalizedSection
local notation "C" => actualBookPhysicalRadialDirections

theorem actualBookFiniteVNormalizedSection_compact (X : Set V) (hX : X.Finite)
    (q : V) (h : V →L[ℝ] ℝ) : IsCompact (T X q h) :=
  ((hX.sdiff : (X\{q}).Finite).image (N q h)).isCompact_convexHull ℝ

private theorem normalized_generator_height (X : Set V) (q : V) (h : V →L[ℝ] ℝ)
    (hH : ∀ v∈X\{q}, 0<h (v-q)) {x : V} (hx : x∈X\{q}) :
    h (N q h x) = 1 := by
  rw [actualBookFiniteVNormalize,map_smul,smul_eq_mul,inv_mul_cancel₀ (hH x hx).ne']

theorem actualBookFiniteVNormalizedSection_height (X : Set V) (q : V) (h : V →L[ℝ] ℝ)
    (hH : ∀ v∈X\{q}, 0<h (v-q)) {u : V} (hu : u∈T X q h) : h u = 1 := by
  let J : Set V := {y | h y=1}
  have hCv : Convex ℝ J := by
    intro x hx y hy a b _ _ hab
    change h x=1 at hx
    change h y=1 at hy
    change h (a • x+b • y)=1
    rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]
  exact convexHull_min (by
    rintro _ ⟨x,hx,rfl⟩
    exact normalized_generator_height X q h hH hx) hCv hu

theorem actualBookFiniteVNormalizedSection_mem_radial (X : Set V) (q : V) (hq : q∈convexHull ℝ X)
    (h : V →L[ℝ] ℝ) (hH : ∀ v∈X\{q}, 0<h (v-q)) :
    T X q h ⊆ C (convexHull ℝ X) q := by
  apply convexHull_min _ (actualBookPhysicalRadial_convex (convex_convexHull ℝ X) hq)
  rintro _ ⟨x,hx,rfl⟩
  have hp := hH x hx
  refine ⟨h (x-q),hp,?_⟩
  rw [actualBookFiniteVNormalize,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,add_sub_cancel]
  exact subset_convexHull ℝ X hx.1

/-- Normalize an arbitrary noncentral actual point using its own
finite convex coefficients. Positive height and membership in the
exact physical base are derived, including the singleton case. -/
theorem actualBookFiniteV_actualDisplacement_normalizes (X : Set V) (hX : X.Finite) (q : V)
    (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (h : V →L[ℝ] ℝ) (hH : ∀ v∈X\{q}, 0<h (v-q))
    {x : V} (hx : x∈convexHull ℝ X) (hxq : x≠q) :
    0 < h (x-q) ∧ N q h x∈T X q h := by
  classical
  let s := hX.toFinset
  have hqS : q∈s := hX.mem_toFinset.mpr (extremePoints_convexHull_subset hq)
  have hxS : x∈convexHull ℝ (s : Set V) := by simpa only [s,Set.Finite.coe_toFinset] using hx
  obtain ⟨a,hA,hA1,hAX⟩ := Finset.mem_convexHull'.mp hxS
  let J := s.erase q
  have hDispl : (∑ v∈J, a v • (v-q)) = x-q := by
    calc
      _ = (∑ v∈insert q J, a v • (v-q)) := by
        rw [Finset.sum_insert (Finset.notMem_erase q s),sub_self,smul_zero,zero_add]
      _ = (∑ v∈s, a v • (v-q)) := by dsimp only [J]; rw [Finset.insert_erase hqS]
      _ = _ := by simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hA1,hAX,one_smul]
  have hGen (v : V) (hv : v∈J) : v∈X\{q} :=
    ⟨hX.mem_toFinset.mp (Finset.mem_of_mem_erase hv),Finset.ne_of_mem_erase hv⟩
  have hNN (v : V) (hv : v∈J) : 0≤a v := hA v (Finset.mem_of_mem_erase hv)
  let p := h (x-q)
  have hTot : (∑ v∈J, a v * h (v-q)) = p := by
    change (∑ v∈J, a v * h (v-q)) = h (x-q)
    rw [←hDispl,map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul,smul_eq_mul]
  have hp0 : 0≤p := hTot ▸ Finset.sum_nonneg (fun v hv ↦ mul_nonneg (hNN v hv) (hH v (hGen v hv)).le)
  have hp : 0<p := by
    by_contra! hn
    have hpZ := hn.antisymm hp0
    have hZ := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv ↦
      mul_nonneg (hNN v hv) (hH v (hGen v hv)).le)).mp (hTot.trans hpZ)
    have hEmpty : (∑ v∈J, a v • (v-q)) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [(mul_eq_zero.mp (hZ v hv)).resolve_right (hH v (hGen v hv)).ne',zero_smul]
    exact hxq (sub_eq_zero.mp (hDispl.symm.trans hEmpty))
  refine ⟨hp,?_⟩
  let w (v : V) := (a v * h (v-q))/p
  have hW (v : V) (hv : v∈J) : 0≤w v :=
    div_nonneg (mul_nonneg (hNN v hv) (hH v (hGen v hv)).le) hp.le
  have hW1 : (∑ v∈J, w v)=1 := by
    change (∑ v∈J, a v * h (v-q)/p)=1
    rw [←Finset.sum_div,hTot,div_self hp.ne']
  have hM : (∑ v∈J, w v • N q h v) ∈ T X q h :=
    (convex_convexHull ℝ _).sum_mem hW hW1
      (fun v hv ↦ subset_convexHull ℝ _ ⟨v,hGen v hv,rfl⟩)
  have hId : (∑ v∈J, w v • N q h v)=N q h x := calc
    _ = p⁻¹ • (∑ v∈J, a v • (v-q)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [actualBookFiniteVNormalize,smul_smul,smul_smul]
      have he : w v * (h (v-q))⁻¹ = p⁻¹*a v := calc
        _ = (a v*h (v-q)*p⁻¹)*(h (v-q))⁻¹ := by dsimp only [w]; rw [div_eq_mul_inv]
        _ = p⁻¹*a v*(h (v-q)*(h (v-q))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hH v (hGen v hv)).ne',mul_one]
      rw [he]
    _ = _ := congrArg (fun z : V ↦ p⁻¹ • z) hDispl
  exact hId ▸ hM

/-- Exact genuine positive-step section, not a closure or a cone
for a substitute presentation. The statement is on the original
physical covectors even when the section is empty. -/
theorem actualBookFiniteVNormalizedSection_eq_trueSlice (X : Set V) (hX : X.Finite)
    (q : V) (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (h : V →L[ℝ] ℝ) (hH : ∀ v∈X\{q}, 0<h (v-q)) :
    T X q h = C (convexHull ℝ X) q ∩ {u | h u = 1} := by
  ext u
  constructor
  · intro hu
    exact ⟨actualBookFiniteVNormalizedSection_mem_radial X q (extremePoints_subset hq) h hH hu,
      actualBookFiniteVNormalizedSection_height X q h hH hu⟩
  · rintro ⟨⟨t,ht,htQ⟩,h1⟩
    change h u=1 at h1
    have htH : h (q+t • u-q)=t := by
      rw [add_sub_cancel_left,map_smul,h1,smul_eq_mul,mul_one]
    have htneq : q+t • u≠q := by
      intro he
      rw [he,sub_self,map_zero] at htH
      exact ht.ne' htH.symm
    have hBase := (actualBookFiniteV_actualDisplacement_normalizes X hX q hq h hH htQ htneq).2
    have hNorm : N q h (q+t • u)=u := by
      rw [actualBookFiniteVNormalize,htH,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    exact hNorm ▸ hBase

#print axioms actualBookFiniteVNormalizedSection_compact
#print axioms actualBookFiniteVNormalizedSection_mem_radial
#print axioms actualBookFiniteV_actualDisplacement_normalizes
#print axioms actualBookFiniteVNormalizedSection_eq_trueSlice
end CannasHarness.Chapter28ActualBookFiniteVNormalizedSection

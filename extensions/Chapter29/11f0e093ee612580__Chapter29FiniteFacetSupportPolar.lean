import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29FiniteFacetSupportPolar

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (normal : I→E) (c : I→ℝ) (s : Finset I)

/-- The literal finite closed halfspace intersection, with no assumed
local tangent or normal cone. -/
def finiteHalfspacePolytope : Set (E→L[ℝ]ℝ) :=
  {x | ∀i∈s,x (normal i)≤c i}

local notation "P" => finiteHalfspacePolytope normal c s

/-- One positive common window for every inequality, even when the
inactive slacks are all different and some vanish on the active set. -/
theorem nativeFiniteFeasibleDirection
    (x d : E→L[ℝ]ℝ) (hx:x∈P)
    (hd : ∀i∈s,x (normal i)=c i→d (normal i)≤0) :
    ∃ r:ℝ,0<r∧∀t∈Ico 0 r,x+t•d∈P := by
  classical
  let ε (i:I) : ℝ := if x (normal i)=c i then 1 else
    (c i-x (normal i))/(|d (normal i)|+1)
  have hε (i:I)(hi:i∈s) : 0<ε i := by
    by_cases h : x (normal i)=c i
    · simp [ε,h]
    · rw [show ε i=(c i-x (normal i))/(|d (normal i)|+1) by simp [ε,h]]
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx i hi) h)) (by positivity)
  let z := insert (1:ℝ) (s.image ε)
  have hz : z.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let r := z.min' hz
  have hr : 0<r := by
    obtain ⟨q,hq,h⟩ : ∃ q∈z,q=r := ⟨r,Finset.min'_mem _ _,rfl⟩
    rw [←h]
    rcases Finset.mem_insert.mp hq with h1|h1
    · rw [h1]; norm_num
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h1
      exact hε i hi
  have hmin (i:I)(hi:i∈s) : r≤ε i :=
    Finset.min'_le z _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε hi))
  refine ⟨r,hr,?_⟩
  intro t ht i hi
  change x (normal i)+t*d (normal i)≤c i
  by_cases ha : x (normal i)=c i
  · have hn := mul_nonpos_of_nonneg_of_nonpos ht.1 (hd i hi ha)
    linarith
  · have htε := ht.2.trans_le (hmin i hi)
    rw [show ε i=(c i-x (normal i))/(|d (normal i)|+1) by simp [ε,ha]] at htε
    have hsmall := (lt_div_iff₀ (show 0 < |d (normal i)| + 1 by positivity)).mp htε
    have hh : d (normal i)≤|d (normal i)|+1 := by linarith [le_abs_self (d (normal i))]
    have hw := mul_le_mul_of_nonneg_left hh ht.1
    linarith

/-- A global support direction is precisely polar to the feasible
one-sided directions determined by the true active inequalities. -/
theorem nativeFinite_support_iff_directionPolar (x:E→L[ℝ]ℝ) (hx:x∈P) (v:E) :
    (∀ y∈P,y v≤x v) ↔
      ∀d:E→L[ℝ]ℝ,(∀i∈s,x (normal i)=c i→d (normal i)≤0)→d v≤0 := by
  constructor
  · intro h d hd
    obtain ⟨r,hr,hR⟩ := nativeFiniteFeasibleDirection normal c s x d hx hd
    let t : ℝ := r/2
    have ht : 0<t := by dsimp [t]; linarith
    have htr : t<r := by dsimp [t]; linarith
    have hw := h (x+t•d) (hR t ⟨ht.le,htr⟩)
    change x v+t*d v≤x v at hw
    by_contra! hpos
    linarith [mul_pos ht hpos]
  · intro h y hy
    have hh := h (y-x) (fun i hi ha↦by
      change y (normal i)-x (normal i)≤0
      rw [sub_nonpos,ha]
      exact hy i hi)
    exact sub_nonpos.mp hh

variable [FiniteDimensional ℝ E]

/-- No chosen basis needed for the entire actual active span. -/
theorem nativeFinite_support_mem_active_span (x:E→L[ℝ]ℝ) (hx:x∈P)
    (v:E) (hv:∀ y∈P,y v≤x v) :
    v∈Submodule.span ℝ {n:E | ∃i∈s,x (normal i)=c i∧normal i=n} := by
  let V := Submodule.span ℝ {n:E | ∃i∈s,x (normal i)=c i∧normal i=n}
  by_contra hn
  change v∉V at hn
  obtain ⟨f,hf,hVan⟩ := V.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let d : E→L[ℝ]ℝ := f.toContinuousLinearMap
  have hZero (i:I)(hi:i∈s)(ha:x (normal i)=c i) : d (normal i)=0 := by
    have hmem : f (normal i)∈V.map f :=
      Submodule.mem_map.mpr ⟨normal i,Submodule.subset_span ⟨i,hi,ha,rfl⟩,rfl⟩
    rw [hVan] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  have h := (nativeFinite_support_iff_directionPolar normal c s x hx v).mp hv
  have h₁ := h d (fun i hi ha↦(hZero i hi ha).le)
  have h₂ := h (-d) (fun i hi ha↦by simp [hZero i hi ha])
  change -d v≤0 at h₂
  exact hf (le_antisymm h₁ (neg_nonpos.mp h₂))

variable {J : Type*} [Fintype J]
variable (b : Basis J ℝ E) (idx : J→I) (hidx : ∀j,idx j∈s)
  (hb:∀j,b j=normal (idx j))

include hidx hb in
/-- If an actual basis lists all active rows, then the global supporting
cone is exactly the nonnegative orthant on those actual rows. The
inactive coordinates vanish; positivity is not assumed. -/
theorem nativeFinite_support_iff_active_basis (x:E→L[ℝ]ℝ) (hx:x∈P) (v:E)
    (hCover:∀i∈s,x (normal i)=c i→i∈range idx) :
    (∀ y∈P,y v≤x v) ↔
      (∀j:J,0≤b.coord j v) ∧
      (∀j:J,x (normal (idx j))≠c (idx j)→b.coord j v=0) := by
  classical
  constructor
  · intro hv
    have h := (nativeFinite_support_iff_directionPolar normal c s x hx v).mp hv
    have hNeg (j:J) : 0≤b.coord j v := by
      have hh := h (-(b.coord j).toContinuousLinearMap) (by
        intro i hi ha
        obtain ⟨k,rfl⟩ := hCover i hi ha
        change -b.coord j (normal (idx k))≤0
        rw [←hb]
        by_cases h : k=j
        · subst k; simp [Basis.coord_apply,Basis.repr_self]
        · simp [Basis.coord_apply,Basis.repr_self,Ne.symm h])
      change -b.coord j v≤0 at hh
      exact neg_nonpos.mp hh
    refine ⟨hNeg,fun j hj↦le_antisymm ?_ (hNeg j)⟩
    have hh := h (b.coord j).toContinuousLinearMap (by
      intro i hi ha
      obtain ⟨k,rfl⟩ := hCover i hi ha
      have hk : k≠j := fun hkj↦hj (hkj ▸ ha)
      change b.coord j (normal (idx k))≤0
      rw [←hb]
      simp [Basis.coord_apply,Basis.repr_self,Ne.symm hk])
    exact hh
  · rintro ⟨hpos,hzero⟩ y hy
    have hc : ∀j:J,(b.repr v j)*(y-x) (b j)≤0 := by
      intro j
      by_cases ha : x (normal (idx j))=c (idx j)
      · refine mul_nonpos_of_nonneg_of_nonpos (hpos j) ?_
        rw [hb]
        change y (normal (idx j))-x (normal (idx j))≤0
        rw [sub_nonpos,ha]
        exact hy _ (hidx j)
      · have he : b.repr v j=0 := hzero j ha
        rw [he,zero_mul]
    apply sub_nonpos.mp
    change (y-x) v≤0
    rw [←b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_nonpos (fun j _↦hc j)

end CannasHarness.Chapter29FiniteFacetSupportPolar

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
open Set Filter Topology

namespace CannasHarness.NativeConicSparse

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nonnegative linear combination of a finite family admits a positive
representation on a linearly independent subfamily. No pointedness or
independence of the original weights is required. -/
theorem exists_independent_conic_support (w : ι → E) (y : E)
    (hy : ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, 0 ≤ c i) ∧ ∑ i ∈ s, c i • w i = y) :
    ∃ (s : Finset ι) (c : ι → ℝ), LinearIndepOn ℝ w (↑s : Set ι) ∧
      (∀ i ∈ s, 0 < c i) ∧ ∑ i ∈ s, c i • w i = y := by
  classical
  let P := fun n : ℕ => ∃ (s : Finset ι) (c : ι → ℝ),
    s.card = n ∧ (∀ i ∈ s, 0 < c i) ∧ ∑ i ∈ s, c i • w i = y
  have shrink (s : Finset ι) (c : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ c i) :
      ∑ i ∈ s.filter (fun j => 0 < c j), c i • w i = ∑ i ∈ s, c i • w i := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hf
    have h0 : c i = 0 := le_antisymm (le_of_not_gt (fun h => hf (Finset.mem_filter.mpr ⟨hi,h⟩))) (hn i hi)
    rw [h0,zero_smul]
  have hP : ∃ n, P n := by
    obtain ⟨s,c,hc,he⟩ := hy
    refine ⟨_,s.filter (fun j => 0 < c j),c,rfl,?_,(shrink s c hc).trans he⟩
    exact fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨s,c,hs,hc,he⟩ := Nat.find_spec hP
  refine ⟨s,c,?_,hc,he⟩
  by_contra hn
  obtain ⟨d,hd,i,hi,hid⟩ := not_linearIndepOn_finset_iff.mp hn
  have hrel : ∃ a : ι → ℝ, (∑ j ∈ s, a j • w j = 0) ∧ ∃ j ∈ s, 0 < a j := by
    by_cases h : 0 < d i
    · exact ⟨d,hd,i,hi,h⟩
    · refine ⟨fun j => -d j,?_,i,hi,by linarith [lt_of_le_of_ne (le_of_not_gt h) hid]⟩
      simp only [neg_smul,Finset.sum_neg_distrib,hd,neg_zero]
  obtain ⟨a,ha,j,hj,hja⟩ := hrel
  let T := s.filter (fun k => 0 < a k)
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image T (fun l => c l / a l)
    ⟨j, Finset.mem_filter.mpr ⟨hj,hja⟩⟩
  have hkS := (Finset.mem_filter.mp hk).1
  have hkA := (Finset.mem_filter.mp hk).2
  let t := c k / a k
  have ht : 0 < t := div_pos (hc k hkS) hkA
  let b := fun l => c l - t * a l
  have hb (l : ι) (hl : l ∈ s) : 0 ≤ b l := by
    by_cases h : 0 < a l
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (hmin l (Finset.mem_filter.mpr ⟨hl,h⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (hc l hl).le)
  have hbk : b k = 0 := by
    dsimp [b,t]
    rw [div_mul_cancel₀ _ hkA.ne', sub_self]
  have heb : ∑ l ∈ s, b l • w l = y := by
    simp only [b,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,ha,smul_zero,sub_zero,he]
  let R := s.filter (fun l => 0 < b l)
  have hstrict : R ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., by
    intro eq
    have hh : k ∈ R := by rw [eq]; exact hkS
    change k ∈ s.filter (fun l => 0 < b l) at hh
    exact (not_lt_of_ge hbk.le) (Finset.mem_filter.mp hh).2⟩
  have hnew : P R.card := ⟨R,b,rfl,fun l hl => (Finset.mem_filter.mp hl).2,(shrink s b hb).trans heb⟩
  have hlt : R.card < Nat.find hP := (Finset.card_lt_card hstrict).trans_le hs.le
  exact (Nat.find_min hP hlt) hnew


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

def finiteWeightCone [Fintype ι] (w : ι → V) : Set V :=
  {y | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • w i = y}

private theorem independent_leftInverse (w : ι → V) (s : Finset ι)
    (hs : LinearIndepOn ℝ w (↑s : Set ι)) :
    ∃ L : V →L[ℝ] (s → ℝ), ∀ c : s → ℝ,
      L (∑ i : s, c i • w i) = c := by
  let C := Fintype.linearCombination ℝ (fun i : s => w i)
  have hC : Function.Injective C :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hs
  obtain ⟨L,hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  refine ⟨⟨L,L.continuous_of_finiteDimensional⟩,?_⟩
  intro c
  exact LinearMap.congr_fun hL c

/-- Small cone vectors always admit nonnegative coefficients smaller
than any specified positive box radius, even for nonpointed cones. -/
theorem eventually_small_conic_coefficients [Fintype ι] (w : ι → V) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : V), y ∈ finiteWeightCone w →
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ c i < ε) ∧ ∑ i, c i • w i = y := by
  classical
  let I := {s : Finset ι // LinearIndepOn ℝ w (↑s : Set ι)}
  have hL : ∀ s : I, ∃ L : V →L[ℝ] (s.val → ℝ), ∀ c : s.val → ℝ,
      L (∑ i : s.val, c i • w i) = c :=
    fun s => independent_leftInverse w s.val s.property
  choose L hL using hL
  have hN (s : I) : ∀ᶠ y in 𝓝 (0 : V), ∀ j : s.val, L s y j < ε := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun y => L s y j) (0 : V) :=
      ((continuous_apply j).comp (L s).continuous).continuousAt
    have hp : L s 0 j < ε := by simpa using hε
    exact hc.eventually_lt continuousAt_const hp
  filter_upwards [Filter.eventually_all.mpr hN] with y hy
  rintro ⟨c,hc,hr⟩
  obtain ⟨s,b,hs,hb,hbs⟩ := exists_independent_conic_support w y
    ⟨Finset.univ,c,fun i _ => hc i,hr⟩
  let si : I := ⟨s,hs⟩
  let c' := fun j : ι => if j ∈ s then b j else 0
  have he : ∑ i : s, b i • w i = y := by
    rw [← Finset.sum_attach] at hbs
    exact hbs
  have hbb : L si y = fun j : s => b j := by rw [← he]; exact hL si (fun j : s => b j)
  refine ⟨c',fun j => ?_,?_⟩
  · by_cases hj : j ∈ s
    · have hh := hy si (⟨j,hj⟩ : s)
      rw [hbb] at hh
      exact ⟨by simpa [c',hj] using (hb j hj).le,by simpa [c',hj] using hh⟩
    · simp [c',hj,hε]
  · rw [← hbs]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [c',hj])).symm.trans
      (Finset.sum_congr rfl (fun j hj => by simp [c',hj]))


/-- The finite cone is a finite union of closed independent orthant
images. The result does not exclude lines or zero generators. -/
theorem finiteWeightCone_isClosed [Fintype ι] (w : ι → V) :
    IsClosed (finiteWeightCone w) := by
  classical
  let I := {s : Finset ι // LinearIndepOn ℝ w (↑s : Set ι)}
  have hL : ∀ s : I, ∃ L : V →L[ℝ] (s.val → ℝ), ∀ c : s.val → ℝ,
      L (∑ i : s.val, c i • w i) = c :=
    fun s => independent_leftInverse w s.val s.property
  choose L hL using hL
  let K := fun s : I => {y : V | (∀ j : s.val, 0 ≤ L s y j) ∧ ∑ j : s.val, L s y j • w j = y}
  have hK (s : I) : IsClosed (K s) := by
    have h0 : IsClosed (⋂ j : s.val, {y : V | 0 ≤ L s y j}) :=
      isClosed_iInter (fun j => isClosed_le continuous_const ((continuous_apply j).comp (L s).continuous))
    have h1 : Continuous fun y => ∑ j : s.val, L s y j • w j :=
      continuous_finsetSum _ (fun j _ => (((continuous_apply j).comp (L s).continuous)).smul continuous_const)
    have he : K s = (⋂ j : s.val, {y : V | 0 ≤ L s y j}) ∩ {y | ∑ j : s.val, L s y j • w j = y} := by
      ext y
      simp [K]
    rw [he]
    exact h0.inter (isClosed_eq h1 continuous_id)
  have he : finiteWeightCone w = ⋃ s : I, K s := by
    ext y
    constructor
    · rintro ⟨c,hc,hcy⟩
      obtain ⟨s,b,hs,hb,hbs⟩ := exists_independent_conic_support w y
        ⟨Finset.univ,c,fun i _ => hc i,hcy⟩
      let si : I := ⟨s,hs⟩
      have hc' : ∑ i : s, b i • w i = y := by rw [← Finset.sum_attach] at hbs; exact hbs
      have hh : L si y = fun j : s => b j := by rw [← hc']; exact hL si (fun j : s => b j)
      refine mem_iUnion.mpr ⟨si,?_⟩
      change (∀ j : s, 0 ≤ L si y j) ∧ ∑ j : s, L si y j • w j = y
      rw [hh]
      exact ⟨fun j => (hb j j.property).le,hc'⟩
    · intro hy
      obtain ⟨s,hs⟩ := mem_iUnion.mp hy
      let b := fun j : ι => if hj : j ∈ s.val then L s y ⟨j,hj⟩ else 0
      have hh : (∀ j : s.val, 0 ≤ L s y j) ∧ ∑ j : s.val, L s y j • w j = y := hs
      refine ⟨b,fun j => ?_,?_⟩
      · by_cases hj : j ∈ s.val
        · simpa [b,hj] using hh.1 ⟨j,hj⟩
        · simp [b,hj]
      · have heq : ∑ j : s.val, b j • w j = ∑ j ∈ s.val, b j • w j :=
          Finset.sum_attach s.val (fun j => b j • w j)
        rw [← hh.2]
        calc
          ∑ j, b j • w j = ∑ j ∈ s.val, b j • w j :=
            (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [b,hj])).symm
          _ = ∑ j : s.val, b j • w j := heq.symm
          _ = ∑ j : s.val, L s y j • w j := Finset.sum_congr rfl (fun j _ => by simp [b,j.property])
  rw [he]
  exact isClosed_iUnion_of_finite hK

end CannasHarness.NativeConicSparse

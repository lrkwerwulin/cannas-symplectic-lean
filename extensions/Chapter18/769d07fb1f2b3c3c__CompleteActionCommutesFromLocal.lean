import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! Cannas da Silva Lemma 18.11, exact abstract real-time grid step.
Two already constructed continuous real actions with genuinely
commuting small rectangles locally commute at all real times. The
finite uniform radius is needed only on the compact already ordered
orbit rectangle for the particular endpoints, not on the manifold. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
open Set Filter Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch18CompleteActionGrid

private theorem exists_step (a e : ℝ) (he : 0 < e) :
    ∃ n : ℕ, 0 < n ∧ |a / (n : ℝ)| < e := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|a| / e)
  have hp : 0 < (n : ℝ) := (div_nonneg (abs_nonneg _) he.le).trans_lt hn
  refine ⟨n,by exact_mod_cast hp,?_⟩
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact ((div_lt_iff₀ he).mp hn).trans_eq (mul_comm _ _)

private theorem grid_in_uIcc (a : ℝ) (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (j : ℝ) * (a / (n : ℝ)) ∈ uIcc 0 a := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (j : ℝ) / (n : ℝ)
  have h₀ : 0 ≤ x := div_nonneg (by positivity) hn'.le
  have h₁ : x ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
  have he : (j : ℝ) * (a / (n : ℝ)) = x * a := by unfold x; ring
  rw [he]
  rcases le_total 0 a with ha|ha
  · rw [uIcc_of_le ha]
    exact ⟨mul_nonneg h₀ ha,(mul_le_mul_of_nonneg_right h₁ ha).trans_eq (one_mul _)⟩
  · rw [uIcc_of_ge ha]
    exact ⟨(one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right h₁ ha),mul_nonpos_of_nonneg_of_nonpos h₀ ha⟩

private theorem compact_common_radius {X : Type*} [TopologicalSpace X] (A : Set X)
    (hA : IsCompact A)
    (P : X → ℝ → ℝ → Prop)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ r > (0 : ℝ),
      ∀ y ∈ U, ∀ s t : ℝ, |s| < r → |t| < r → P y s t) :
    ∃ r > (0 : ℝ), ∀ x ∈ A, ∀ s t : ℝ, |s| < r → |t| < r → P x s t := by
  classical
  choose U hU hp r hr hP using hlocal
  have hCover : A ⊆ ⋃ p : X, U p := fun x _ => mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨J,hJ⟩ := hA.elim_finite_subcover U hU hCover
  let R : Finset ℝ := insert 1 (J.image r)
  let e := R.min' ⟨1,Finset.mem_insert_self _ _⟩
  have heR : e ∈ R := Finset.min'_mem _ _
  have he : 0 < e := by
    rcases Finset.mem_insert.mp heR with h | h
    · rw [h]
      norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact hi ▸ hr i
  refine ⟨e,he,?_⟩
  intro x hx s t hs ht
  obtain ⟨p,hpJ,hxU⟩ := mem_iUnion₂.mp (hJ hx)
  have hle : e ≤ r p := Finset.min'_le R _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpJ))
  exact hP p x hxU s t (hs.trans_le hle) (ht.trans_le hle)

/-- Globalize actual commuting rectangles for two true continuous
real time actions, without constructing any new flow. -/
theorem two_real_actions_commute_of_local {X : Type*} [TopologicalSpace X]
    (F G : ℝ → X → X)
    (hF₀ : F 0 = id) (hG₀ : G 0 = id)
    (hF : ∀ u v : ℝ, F (u+v) = F u ∘ F v)
    (hG : ∀ u v : ℝ, G (u+v) = G u ∘ G v)
    (hFc : Continuous (fun z : ℝ × X => F z.1 z.2))
    (hGc : Continuous (fun z : ℝ × X => G z.1 z.2))
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ r > (0 : ℝ),
      ∀ y ∈ U, ∀ s t : ℝ, |s| < r → |t| < r → F s (G t y) = G t (F s y))
    (x : X) (s t : ℝ) : F s (G t x) = G t (F s x) := by
  let Q := uIcc (0 : ℝ) s ×ˢ uIcc (0 : ℝ) t
  let b : ℝ × ℝ → X := fun z => G z.2 (F z.1 x)
  have hb : Continuous b := hGc.comp
    (continuous_snd.prodMk (hFc.comp (continuous_fst.prodMk continuous_const)))
  let A := b '' Q
  have hA : IsCompact A := (isCompact_uIcc.prod isCompact_uIcc).image hb
  obtain ⟨r,hr,hsmall⟩ := compact_common_radius A hA
    (fun y u v => F u (G v y) = G v (F u y)) hlocal
  obtain ⟨N,hN,hNs⟩ := exists_step s r hr
  obtain ⟨M,hM,hMt⟩ := exists_step t r hr
  let d := s / (N : ℝ)
  let e := t / (M : ℝ)
  have hAddF (a b : ℝ) (y : X) : F (a+b) y = F a (F b y) := congrFun (hF a b) y
  have hAddG (a b : ℝ) (y : X) : G (a+b) y = G a (G b y) := congrFun (hG a b) y
  have hzeroF (y : X) : F 0 y = y := congrFun hF₀ y
  have hzeroG (y : X) : G 0 y = y := congrFun hG₀ y
  have hsuc (a : ℝ) (n : ℕ) : (((n+1 : ℕ) : ℝ)*a) = a+(n : ℝ)*a := by
    push_cast
    ring
  have hstep (u : ℕ) (hu : u < N) (v : ℕ) (hv : v ≤ M) :
      F d (G ((v : ℝ)*e) (F ((u : ℝ)*d) x)) =
        G ((v : ℝ)*e) (F (((u+1 : ℕ) : ℝ)*d) x) := by
    induction v with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,hzeroG,hsuc,hAddF]
    | succ v ih =>
      have hv' : v ≤ M := (Nat.le_succ v).trans hv
      let y := G ((v : ℝ)*e) (F ((u : ℝ)*d) x)
      have hy : y ∈ A := ⟨((u : ℝ)*d,(v : ℝ)*e),
        ⟨grid_in_uIcc s N u hN hu.le,grid_in_uIcc t M v hM hv'⟩,rfl⟩
      rw [hsuc, hAddG e ((v : ℝ)*e),hAddG e ((v : ℝ)*e)]
      exact (hsmall y hy d e hNs hMt).trans (congrArg (G e) (ih hv'))
  have hind (u : ℕ) (hu : u ≤ N) :
      F ((u : ℝ)*d) (G ((M : ℝ)*e) x) =
        G ((M : ℝ)*e) (F ((u : ℝ)*d) x) := by
    induction u with
    | zero => simp only [Nat.cast_zero,zero_mul,hzeroF]
    | succ u ih =>
      have hu' : u < N := hu
      calc
        _ = F d (F ((u : ℝ)*d) (G ((M : ℝ)*e) x)) := by rw [hsuc,hAddF]
        _ = F d (G ((M : ℝ)*e) (F ((u : ℝ)*d) x)) := congrArg (F d) (ih hu'.le)
        _ = _ := hstep u hu' M le_rfl
  have hs : (N : ℝ)*d = s := by
    dsimp [d]
    field_simp [show (N : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hN)]
  have ht : (M : ℝ)*e = t := by
    dsimp [e]
    field_simp [show (M : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hM)]
  simpa only [hs,ht] using hind N le_rfl

end CannasHarness.Smooth.Ch18CompleteActionGrid

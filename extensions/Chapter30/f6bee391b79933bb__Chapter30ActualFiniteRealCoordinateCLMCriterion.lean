import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A finite real-coordinate CLM criterion; no project imports or geometry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
local notation "Y" => (ι → ℝ)

/-- An actual algebraic linear functional is represented by the
coefficients it reads on the genuine unit coordinate vectors. -/
theorem book_real_coordinate_linear_functional_apply [DecidableEq ι]
    (L : Y →ₗ[ℝ] ℝ) (b : Y) :
    L b = ∑ i, L (Pi.single i (1:ℝ) : Y) * b i := by
  have hs (i : ι) :
      (Pi.single i (b i) : Y) = (b i) • (Pi.single i (1:ℝ) : Y) := by
    rw [← Pi.single_smul',smul_eq_mul,mul_one]
  calc
    L b = L (∑ i, (Pi.single i (b i) : Y)) :=
      congrArg (fun y : Y => L y) (Finset.univ_sum_single b).symm
    _ = ∑ i, L (Pi.single i (b i) : Y) := map_sum L _ _
    _ = ∑ i, L (Pi.single i (1:ℝ) : Y) * b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i,map_smul,smul_eq_mul,mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine CLM into finite real coordinates is onto exactly
when its composite with each nonzero coefficient scalar is onto.
The reverse implication uses a nonzero annihilator of a genuinely
proper range, not a supplied rank or a choice of basis of the source. -/
theorem book_clm_real_coordinates_surjective_iff_scalar_onto
    (D : E →L[ℝ] Y) :
    Surjective D ↔
      ∀ a : Y, a ≠ 0 → Surjective (fun x : E => ∑ i, a i * D x i) := by
  classical
  constructor
  · intro hD a ha b
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hn
      apply ha
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    let y : Y := Pi.single i (b / a i)
    obtain ⟨x,hx⟩ := hD y
    refine ⟨x,?_⟩
    change (∑ j, a j * D x j) = b
    rw [hx]
    calc
      _ = a i * y i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hz : y j = 0 :=
            Pi.single_eq_of_ne (M := fun _ : ι => ℝ) hji (b / a i)
          rw [hz,mul_zero]
        · intro hi'
          exact (hi' (Finset.mem_univ i)).elim
      _ = b := by
        change a i * (Pi.single i (b / a i) : Y) i = b
        rw [Pi.single_eq_same,mul_comm,div_mul_cancel₀ _ hi]
  · intro hAll
    by_contra hD
    let d : E →ₗ[ℝ] Y := D.toLinearMap
    have hProper : LinearMap.range d < ⊤ :=
      lt_top_iff_ne_top.mpr (fun h => hD (LinearMap.range_eq_top.mp h))
    obtain ⟨L,hL,hker⟩ := (LinearMap.range d).exists_le_ker_of_lt_top hProper
    let a : Y := fun i => L (Pi.single i (1:ℝ) : Y)
    have hEval (y : Y) : L y = ∑ i, a i * y i :=
      book_real_coordinate_linear_functional_apply L y
    have ha : a ≠ 0 := by
      intro hz
      apply hL
      apply LinearMap.ext
      intro y
      rw [hEval y,hz]
      simp
    obtain ⟨x,hx⟩ := hAll a ha (1:ℝ)
    have hzero : L (d x) = 0 := LinearMap.mem_ker.mp (hker ⟨x,rfl⟩)
    have hone : L (d x) = 1 := (hEval (d x)).trans hx
    exact zero_ne_one (hzero.symm.trans hone)

end Cannas.ActualBookNearbyFree

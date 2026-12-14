import CannasHarness.Chapter28OriginalOrbitCenteredConeChart
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28FinitePolyhedralUnionCone

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal closed linear inequalities in the same normed target. -/
def panelHalfspaceCarrier (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Set E :=
  {p | ∀ i, L i p ≤ b i}

def panelTightPositiveCone (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (p : E) : Set E :=
  {d | ∀ i, L i p = b i → L i d ≤ 0}

theorem panelHalfspaceCarrier_closed (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    IsClosed (panelHalfspaceCarrier L b) := by
  have he : panelHalfspaceCarrier L b = ⋂ i : ι, {x : E | L i x ≤ b i} := by
    ext x
    change (∀ i, L i x ≤ b i) ↔ x ∈ ⋂ i : ι, {y | L i y ≤ b i}
    rw [mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (L i).continuous continuous_const

theorem panelTightPositiveCone_smul (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (p : E)
    {d : E} (hd : d ∈ panelTightPositiveCone L b p) {t : ℝ} (ht : 0 < t) :
    t • d ∈ panelTightPositiveCone L b p := by
  intro i hi
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (hd i hi)

/-- An active, actual polyhedral piece agrees with the translate of
its exact cone on a genuine ball. -/
theorem exists_panelPositiveCone_radius [Finite ι] (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ)
    (p : E) (hp : p ∈ panelHalfspaceCarrier L b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball 0 ε,
      (p+d ∈ panelHalfspaceCarrier L b ↔ d ∈ panelTightPositiveCone L b p) := by
  let U : Set E := ⋂ i : {i : ι // L i p < b i}, {d : E | L i.val (p+d) < b i.val}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((L i.val).continuous.comp (continuous_const.add continuous_id)) continuous_const
  have h0 : (0 : E) ∈ U := mem_iInter.mpr fun i => by
    change L i.val (p+0) < b i.val
    simpa only [add_zero] using i.property
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨ε,hε,fun d hd => ?_⟩
  constructor
  · intro h i hi
    have hm := h i
    rw [map_add,hi] at hm
    linarith
  · intro h i
    by_cases hi : L i p = b i
    · rw [map_add,hi]
      exact add_le_of_nonpos_right (h i hi)
    · have hlt : L i p < b i := lt_of_le_of_ne (hp i) hi
      exact ((mem_iInter.mp (hB hd) ⟨i,hlt⟩)).le

/-- A finite union of actual finite-halfspace pieces has a true
centered positive-cone germ. The cone is the union of precisely the
cones of the pieces containing p, and need not be convex. -/
theorem finiteHalfspaceUnion_exists_centeredPositiveCone {κ : Type*} [Finite κ] [Finite ι]
    (L : κ → ι → E →L[ℝ] ℝ) (b : κ → ι → ℝ) (p : E) :
    ∃ C : Set E, (∀ ⦃d : E⦄, d ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ C) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball 0 ε,
        (p+d ∈ (⋃ j : κ, panelHalfspaceCarrier (L j) (b j)) ↔ d ∈ C) := by
  classical
  let P : κ → Set E := fun j => panelHalfspaceCarrier (L j) (b j)
  let C : κ → Set E := fun j => if p ∈ P j then panelTightPositiveCone (L j) (b j) p else ∅
  have hEach (j : κ) : ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Metric.ball 0 r, (p+d ∈ P j ↔ d ∈ C j) := by
    by_cases hp : p ∈ P j
    · obtain ⟨ε,hε,hEq⟩ := exists_panelPositiveCone_radius (L j) (b j) p hp
      exact ⟨ε,hε,fun d hd => by simpa only [C,if_pos hp] using hEq d hd⟩
    · let U : Set E := (fun d => p+d) ⁻¹' (P j)ᶜ
      have hU : IsOpen U := (panelHalfspaceCarrier_closed (L j) (b j)).isOpen_compl.preimage
        (continuous_const.add continuous_id)
      have h0 : (0 : E) ∈ U := by
        change p+0 ∉ P j
        simpa only [add_zero] using hp
      obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hU 0 h0
      refine ⟨ε,hε,fun d hd => ?_⟩
      have hu : p+d ∉ P j := hB hd
      simpa [C,hp] using hu
  choose r hr hEq using hEach
  let U : Set E := ⋂ j, Metric.ball (0 : E) (r j)
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have h0 : (0 : E) ∈ U := mem_iInter.mpr fun j => Metric.mem_ball_self (hr j)
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨⋃ j, C j,?_,ε,hε,fun d hd => ?_⟩
  · intro d hd t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp hd
    have hp : p ∈ P j := by
      by_contra hn
      simp [C,hn] at hj
    refine mem_iUnion.mpr ⟨j,?_⟩
    have hj' : d ∈ panelTightPositiveCone (L j) (b j) p := by simpa [C,hp] using hj
    simpa [C,hp] using panelTightPositiveCone_smul (L j) (b j) p hj' ht
  · constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j,(hEq j d (mem_iInter.mp (hB hd) j)).mp hj⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j,(hEq j d (mem_iInter.mp (hB hd) j)).mpr hj⟩

#print axioms panelHalfspaceCarrier_closed
#print axioms panelTightPositiveCone_smul
#print axioms exists_panelPositiveCone_radius
#print axioms finiteHalfspaceUnion_exists_centeredPositiveCone
end CannasHarness.Chapter28FinitePolyhedralUnionCone

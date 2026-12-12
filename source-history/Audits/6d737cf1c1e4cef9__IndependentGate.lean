import CannasHarness.Chapter30ActualLiouvilleTopWedge

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Function Set Module MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualTopWedge
namespace RawCh30ActualTopWedge

def rawStandardPlane : LinearMap.BilinForm ℝ (ℝ×ℝ) :=
  LinearMap.mk₂' ℝ ℝ (fun u v : ℝ×ℝ => u.1*v.2-u.2*v.1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def rawOrderedPair (p : Fin 1×Bool) : ℝ×ℝ := if p.2 then (0,1) else (1,0)

/-- An independent concrete signed orientation check, not a
comparison of two absolute values already introduced by definition. -/
theorem raw_actual_ordered_pair_and_reversal :
    let A := actualNormalizedPairedTopWedge rawStandardPlane
    let s := Equiv.swap ((0:Fin 1),false) (0,true)
    A rawOrderedPair=1 ∧ A (rawOrderedPair ∘ s)=-1 ∧ |A (rawOrderedPair ∘ s)|=1 := by
  dsimp only
  have hCan (p q : Fin 1×Bool) :
      rawStandardPlane (rawOrderedPair p) (rawOrderedPair q)=canonicalPairedSkew (Fin 1) p q := by
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    fin_cases i
    fin_cases j
    cases a <;> cases b <;>
      norm_num [rawStandardPlane,rawOrderedPair,canonicalPairedSkew,pairSlotWeight]
  have h0 := actual_normalized_top_wedge_canonical_evaluation rawStandardPlane rawOrderedPair hCan
  have h1 := (actualNormalizedPairedTopWedge rawStandardPlane).map_swap rawOrderedPair
    (by decide : ((0:Fin 1),false)≠(0,true))
  rw [h0] at h1
  exact ⟨h0,h1,by rw [h1,abs_neg,abs_one]⟩

theorem raw_actual_two_pair_undivided_wedge_has_factorial_two
    {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (v : Fin 2×Bool→V)
    (hCan : ∀ p q, B (v p) (v q)=canonicalPairedSkew (Fin 2) p q) :
    actualPairedWedgePower B v=2 := by
  have h := actual_normalized_top_wedge_canonical_evaluation B v hCan
  simp only [actualNormalizedPairedTopWedge,AlternatingMap.smul_apply,smul_eq_mul,
    Fintype.card_fin,Nat.factorial_succ,Nat.factorial_zero] at h
  have hn : (((2:ℝ)⁻¹) * actualPairedWedgePower B v)=1 := by simpa using h
  linarith

section Chart
variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)

theorem raw_actual_chart_signed_unit_on_symplectic_basis
    (w : SymplecticForm ES M) (p : M) (y : ES) (hy : y∈(chartAt ES p).target) :
    ∃ b : Basis (Fin n×Bool) ℝ ES,
      (∀ i j, Form.inChart w.form p y ![b i,b j]=canonicalPairedSkew (Fin n) i j) ∧
      actualNormalizedPairedTopWedge
        (actualAlternatingTwoBilin (Form.inChart w.form p y).toAlternatingMap) b=1 :=
  actual_original_chart_top_exterior_positive_in_symplectic_basis w p y hy

variable [MeasurableSpace M]

theorem raw_original_liouville_measure_integrates_top_exterior
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (p : M) (A : Set ES) (hA : MeasurableSet A) (hSub : A⊆(chartAt ES p).target) :
    η.measure ((chartAt ES p).symm '' A)=
      ∫⁻ y in A, ENNReal.ofReal
        |actualChartNormalizedTopExterior (actualPairedChartOrder n) w p y
          (fun i => EuclideanSpace.single i 1)| ∂volume :=
  actual_original_liouville_chart_integral_of_normalized_top_exterior
    (actualPairedChartOrder n) w η p A hA hSub
end Chart

#print axioms raw_actual_ordered_pair_and_reversal
#print axioms raw_actual_two_pair_undivided_wedge_has_factorial_two
#print axioms raw_actual_chart_signed_unit_on_symplectic_basis
#print axioms raw_original_liouville_measure_integrates_top_exterior
end RawCh30ActualTopWedge

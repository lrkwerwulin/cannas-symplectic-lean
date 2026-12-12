import CannasHarness.Chapter30ActualCircleCurvatureHorizontal

/-! Exact native pullback algebra needed for the actual original
equivariant comparison. Pullbacks compose by the genuine native
derivatives and preserve true linear operations and weighting. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E F H M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace P] [ChartedSpace H P]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)

theorem actual_native_form_pullback_comp {k : ℕ} (f : M→N) (g : N→P)
    (hf : ContMDiff IE IF ∞ f) (hg : ContMDiff IF IH ∞ g)
    (A : Form H P k) :
    (Form.pullback (g ∘ f) A : Form E M k)=Form.pullback f (Form.pullback g A : Form F N k) := by
  funext p
  let L : E→L[ℝ] H := mfderiv IE IH (g ∘ f) p
  let Lf : E→L[ℝ] F := mfderiv IE IF f p
  let Lg : F→L[ℝ] H := mfderiv IF IH g (f p)
  have hL : L=Lg.comp Lf := mfderiv_comp p (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  apply ContinuousAlternatingMap.ext
  intro v
  change A (g (f p)) (fun j => L (v j))=A (g (f p)) (fun j => Lg (Lf (v j)))
  rw [hL]
  rfl

theorem actual_native_form_pullback_sub {k : ℕ} (f : M→N) (A B : Form F N k) :
    (Form.pullback f (A-B) : Form E M k)=Form.pullback f A-Form.pullback f B := by
  funext p
  ext t
  rfl

theorem actual_native_form_pullback_time_weight {k : ℕ} (f : M→N)
    (s : N→ℝ) (A : Form F N k) :
    (Form.pullback f ((fun p : N => s p • A p) : Form F N k) : Form E M k)=
      fun p : M => s (f p) • (Form.pullback f A : Form E M k) p := by
  funext p
  ext t
  rfl

theorem actual_native_one_form_invariant_of_evaluation
    (f : M→M) (α : Form E M 1)
    (h : ∀ p (v : E), Form.eval₁ α (f p) ((show E→L[ℝ] E from mfderiv IE IE f p) v)=
      Form.eval₁ α p v) :
    (Form.pullback f α : Form E M 1)=α := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  change Form.eval₁ (Form.pullback f α : Form E M 1) p (v 0)=Form.eval₁ α p (v 0)
  rw [actual_native_form_eval₁_pullback]
  exact h p (v 0)

#print axioms actual_native_form_pullback_comp
#print axioms actual_native_form_pullback_sub
#print axioms actual_native_form_pullback_time_weight
#print axioms actual_native_one_form_invariant_of_evaluation
end CannasHarness.Smooth.Ch30ActualCircleCoupling

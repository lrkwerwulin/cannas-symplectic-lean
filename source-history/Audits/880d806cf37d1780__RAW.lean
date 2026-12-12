import CannasHarness.Chapter27ActualHW21OriginalInvariantCompatibleJ

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Bundle
open scoped Manifold ContDiff

namespace CannasHW21ActualInvariantJRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21NativePolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype K]
local notation "IM" => 𝓘(ℝ,E)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Raw audit on the original manifold and original chart derivatives,
with no seed metric or different model assumed. In addition to the
raw book claim it derives preservation of the signed form by J and
invariance of the actual induced Riemannian metric. -/
theorem rawOriginalInvariantCompatibleJ (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) :
    ∃ (J : (p : M) → TangentSpace IM p →L[ℝ] TangentSpace IM p)
      (g : SmoothRiemannianMetric E M),
      (∀ p : M, ContDiffOn ℝ ∞
        (fun y : E => show Op E from
          (mfderiv IM IM (chartAt E p) ((chartAt E p).symm y)).comp
            ((J ((chartAt E p).symm y)).comp (mfderiv IM IM (chartAt E p).symm y)))
        (chartAt E p).target) ∧
      (∀ p : M, ∀ u : E, J p (J p u) = -u) ∧
      (∀ p : M, ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v)) ∧
      (∀ p : M, ∀ u v : E, Form.eval₂ w.form p (J p u) (J p v) = Form.eval₂ w.form p u v) ∧
      (∀ (a : T) (p : M) (u : E), J (ψ.action a p) (mfderiv IM IM (ψ.action a) p u) =
        mfderiv IM IM (ψ.action a) p (J p u)) ∧
      ∀ (a : T) (p : M) (u v : E), (g.metric (ψ.action a p)).bilinear
          (mfderiv IM IM (ψ.action a) p u) (mfderiv IM IM (ψ.action a) p v) = (g.metric p).bilinear u v := by
  obtain ⟨J,g,hC,hJJ,hG,hEq⟩ := hw21OriginalInvariantCompatibleJ ψ w hψ
  have hNeg (p : M) (u v : E) :
      Form.eval₂ w.form p u (-v) = -Form.eval₂ w.form p u v := by
    simp only [← hw21TangentFormFlat_eval, map_neg]
  have hSkew (p : M) (u v : E) :
      Form.eval₂ w.form p u v = -Form.eval₂ w.form p v u := by
    simp only [← hw21TangentFormFlat_eval]
    exact hw21FormFlat_skew (show NativeTwoForm E from w.form p) u v
  refine ⟨J,g,?_,hJJ,hG,?_,hEq,?_⟩
  · intro p
    rw [← hw21Chart_target p]
    exact hC p
  · intro p u v
    calc
      Form.eval₂ w.form p (J p u) (J p v) = (g.metric p).bilinear (J p u) v := (hG p _ _).symm
      _ = (g.metric p).bilinear v (J p u) := (g.metric p).symmetric _ _
      _ = Form.eval₂ w.form p v (J p (J p u)) := hG p _ _
      _ = Form.eval₂ w.form p v (-u) := by rw [hJJ]
      _ = -Form.eval₂ w.form p v u := hNeg p v u
      _ = Form.eval₂ w.form p u v := (hSkew p u v).symm
  · intro a p u v
    let d : Op E := mfderiv IM IM (ψ.action a) p
    have hPres (x y : E) : Form.eval₂ w.form (ψ.action a p) (d x) (d y) = Form.eval₂ w.form p x y := by
      have h := congrArg (fun η : Form E M 2 => Form.eval₂ η p x y) (hψ a)
      have he : d ∘ (![x,y] : Fin 2 → E) = ![d x,d y] := by
        funext i
        fin_cases i <;> rfl
      change w.form (ψ.action a p) (d ∘ ![x,y]) = w.form p ![x,y] at h
      rwa [he] at h
    change (g.metric (ψ.action a p)).bilinear (d u) (d v) = (g.metric p).bilinear u v
    calc
      (g.metric (ψ.action a p)).bilinear (d u) (d v) =
          Form.eval₂ w.form (ψ.action a p) (d u) (J (ψ.action a p) (d v)) := hG _ _ _
      _ = Form.eval₂ w.form (ψ.action a p) (d u) (d (J p v)) :=
        congrArg (Form.eval₂ w.form (ψ.action a p) (d u)) (hEq a p v)
      _ = Form.eval₂ w.form p u (J p v) := hPres _ _
      _ = (g.metric p).bilinear u v := (hG _ _ _).symm

#print axioms rawOriginalInvariantCompatibleJ
end CannasHW21ActualInvariantJRAW

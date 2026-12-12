import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! Native product symplectic form used in Cannas Homework 19 (1).
The form is the literal sum of the two projections' pullbacks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E × F)

scoped instance (priority := 10) nativeProductChartedSpace :
    ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N

scoped instance nativeProductManifold
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] :
    IsManifold IP ∞ (M × N) := by
  have h : IsManifold (ModelWithCorners.prod IE IF) ∞ (M × N) :=
    IsManifold.prod (I := IE) (I' := IF) M N
  rw [modelWithCornersSelf_prod]
  exact h

/-- Addition of the actual two pullbacks, not a prescribed block pairing. -/
def actualProductForm {k : ℕ} (A : Form E M k) (B : Form F N k) :
    Form (E × F) (M × N) k :=
  Form.pullback (E := E × F) (@Prod.fst M N) A +
    Form.pullback (E := E × F) (@Prod.snd M N) B

theorem actualProductForm_eval₂ [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    (A : Form E M 2) (B : Form F N 2) (p : M × N) (u v : E × F) :
    Form.eval₂ (actualProductForm A B) p u v =
      Form.eval₂ A p.1 u.1 v.1 + Form.eval₂ B p.2 u.2 v.2 := by
  have h₁ : mfderiv IP IE (@Prod.fst M N) p = ContinuousLinearMap.fst ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have h₂ : mfderiv IP IF (@Prod.snd M N) p = ContinuousLinearMap.snd ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  let A₁ : E [⋀^Fin 2]→L[ℝ] ℝ := A p.1
  let B₁ : F [⋀^Fin 2]→L[ℝ] ℝ := B p.2
  change (A₁.compContinuousLinearMap (mfderiv IP IE (@Prod.fst M N) p) +
    B₁.compContinuousLinearMap (mfderiv IP IF (@Prod.snd M N) p)) ![u,v] =
    A₁ ![u.1,v.1] + B₁ ![u.2,v.2]
  erw [h₁, h₂]
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg₂ (· + ·) (congrArg A₁ (by funext i; fin_cases i <;> rfl))
    (congrArg B₁ (by funext i; fin_cases i <;> rfl))

private theorem inChart_add {k : ℕ} (A B : Form E M k) (p : M) :
    Form.inChart (A + B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext vs
  rfl

private theorem native_add_smooth {k : ℕ} {A B : Form E M k}
    (ha : A.IsSmooth) (hb : B.IsSmooth) : (A + B).IsSmooth := by
  intro p
  rw [inChart_add]
  exact (ha p).add (hb p)

private theorem native_add_closed {k : ℕ} {A B : Form E M k}
    (ha : A.IsSmooth) (hb : B.IsSmooth) (hda : A.IsClosed) (hdb : B.IsClosed) :
    (A + B).IsClosed := by
  intro p y hy
  rw [inChart_add, extDerivWithin_add ((chartAt E p).open_target.uniqueDiffOn y hy)
    ((ha p y hy).differentiableWithinAt (by simp))
    ((hb p y hy).differentiableWithinAt (by simp)),
    hda p y hy, hdb p y hy, add_zero]

open Ch27NativePullback

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The actual product form is smooth, closed and nondegenerate. -/
def actualProductSymplectic (w : SymplecticForm E M) (z : SymplecticForm F N) :
    SymplecticForm (E × F) (M × N) := by
  have hf : ContMDiff IP IE ∞ (@Prod.fst M N) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hg : ContMDiff IP IF ∞ (@Prod.snd M N) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hA := native_pullback_smooth _ hf w.form w.isSymplectic.1
  have hB := native_pullback_smooth _ hg z.form z.isSymplectic.1
  have hAc := native_pullback_closed _ hf w.form w.isSymplectic.1 w.isSymplectic.2.1
  have hBc := native_pullback_closed _ hg z.form z.isSymplectic.1 z.isSymplectic.2.1
  refine ⟨actualProductForm w.form z.form, native_add_smooth hA hB,
    native_add_closed hA hB hAc hBc, ?_⟩
  intro p u hu
  have hx : (u : E × F).1 = 0 := w.isSymplectic.2.2 p.1 u.1 (fun v => by
    have h := hu (v,0)
    rw [actualProductForm_eval₂] at h
    have hz : Form.eval₂ z.form p.2 u.2 0 = 0 :=
      (z.form p.2).map_coord_zero 1 (by rfl)
    simpa only [hz, add_zero] using h)
  have hy : (u : E × F).2 = 0 := z.isSymplectic.2.2 p.2 u.2 (fun v => by
    have h := hu (0,v)
    rw [actualProductForm_eval₂] at h
    have hz : Form.eval₂ w.form p.1 u.1 0 = 0 :=
      (w.form p.1).map_coord_zero 1 (by rfl)
    simpa only [hz, zero_add] using h)
  exact Prod.ext hx hy

theorem actualProductSymplectic_eval₂ (w : SymplecticForm E M) (z : SymplecticForm F N)
    (p : M × N) (u v : E × F) :
    Form.eval₂ (actualProductSymplectic w z).form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 + Form.eval₂ z.form p.2 u.2 v.2 :=
  actualProductForm_eval₂ w.form z.form p u v

#print axioms actualProductForm_eval₂
#print axioms actualProductSymplectic
#print axioms actualProductSymplectic_eval₂
end CannasHarness.Smooth.Ch25HW19

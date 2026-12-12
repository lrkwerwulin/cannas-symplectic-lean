import CannasHarness.NativeMoserCompactEquivariant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter Topology
open ContinuousLinearMap

namespace CannasHarness.NativeEquivariantFormPullback
open NativeUniformMoserNondegeneracy (Form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual pullback by the Fréchet derivative of the coordinate map. -/
def pullback (f : E → E) (B : E → Form E) (x : E) : Form E :=
  (((B (f x)).comp (fderiv ℝ f x)).flip.comp (fderiv ℝ f x)).flip

@[simp] theorem pullback_apply (f : E → E) (B : E → Form E) (x a b : E) :
    pullback f B x a b = B (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) := rfl

theorem flip_contDiffOn {U : Set E} {F : E → Form E}
    (hF : ContDiffOn ℝ 1 F U) : ContDiffOn ℝ 1 (fun x => (F x).flip) U := by
  let L : Form E →L[ℝ] Form E := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv
  letI : SeminormedAddCommGroup (Form E) := ContinuousLinearMap.toSeminormedAddCommGroup
  have hL : ContDiff ℝ 1 (L : Form E → Form E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form E) (F := Form E) L
  exact hL.comp_contDiffOn hF

theorem pullback_contDiffOn {U V : Set E} {f : E → E} {B : E → Form E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hB : ContDiffOn ℝ 1 B V)
    (hmap : MapsTo f U V) : ContDiffOn ℝ 1 (pullback f B) U := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hb : ContDiffOn ℝ 1 (B ∘ f) U := hB.comp (hf.of_le (by decide)) hmap
  have h1 := hb.clm_comp hd
  exact flip_contDiffOn ((flip_contDiffOn h1).clm_comp hd)

private theorem scalar_derivative {H : E → Form E} {x : E}
    (hH : DifferentiableAt ℝ H x) (a b v : E) :
    fderiv ℝ (fun y => H y a b) x v = fderiv ℝ H x v a b := by
  have ha := (hH.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
    (hasFDerivAt_const b x)
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) ha.fderiv
  simpa only [add_apply, comp_apply, zero_apply, map_zero, flip_apply, zero_add] using h

/-- Differentiating the pulled-back form yields the derivative of the original
form and two terms from the actual second derivative of the map. -/
theorem pullback_fderiv_apply {f : E → E} {B : E → Form E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hB : DifferentiableAt ℝ B (f x))
    (hP : DifferentiableAt ℝ (pullback f B) x) (v a b : E) :
    fderiv ℝ (pullback f B) x v a b =
      fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x a) (fderiv ℝ f x b) +
      B (f x) (fderiv ℝ (fderiv ℝ f) x v a) (fderiv ℝ f x b) +
      B (f x) (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x v b) := by
  have hD := (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt_one
  have hfa := hD.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hfb := hD.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  have hb : HasFDerivAt (B ∘ f) ((fderiv ℝ B (f x)).comp (fderiv ℝ f x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E) (G := Form E) x
      hB.hasFDerivAt (hf.differentiableAt (by decide)).hasFDerivAt
  have hs := (hb.clm_apply hfa).clm_apply hfb
  rw [← scalar_derivative hP a b v]
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) hs.fderiv
  simpa only [pullback_apply, Function.comp_apply, add_apply, comp_apply, map_add,
    zero_apply, map_zero, flip_apply, zero_add, add_assoc, add_left_comm, add_comm] using h

/-- The cyclic closedness identity is preserved under the actual C² pullback.
The Hessian terms cancel by symmetry and skewness, not by assuming that the
pullback is already closed. -/
theorem pullback_closed {U V : Set E} {f : E → E} {B : E → Form E}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f U)
    (hB : ContDiffOn ℝ 1 B V) (hmap : MapsTo f U V)
    (hskew : ∀ x ∈ V, ∀ a b, B x a b = -B x b a)
    (hclosed : ∀ x ∈ V, ∀ a b c, fderiv ℝ B x a b c +
      fderiv ℝ B x b c a + fderiv ℝ B x c a b = 0)
    (x : E) (hx : x ∈ U) (a b c : E) :
    fderiv ℝ (pullback f B) x a b c + fderiv ℝ (pullback f B) x b c a +
      fderiv ℝ (pullback f B) x c a b = 0 := by
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  have hbx := (hB.contDiffAt (hV.mem_nhds (hmap hx))).differentiableAt_one
  have hpx := ((pullback_contDiffOn hU hf hB hmap).contDiffAt
    (hU.mem_nhds hx)).differentiableAt_one
  let D := fderiv ℝ f x
  let Q := fderiv ℝ (fderiv ℝ f) x
  have hsym (u v : E) : Q u v = Q v u :=
    (hfx.isSymmSndFDerivAt (by simp)) u v
  rw [pullback_fderiv_apply hfx hbx hpx a b c, pullback_fderiv_apply hfx hbx hpx b c a,
    pullback_fderiv_apply hfx hbx hpx c a b]
  change (fderiv ℝ B (f x) (D a) (D b) (D c) + B (f x) (Q a b) (D c) +
    B (f x) (D b) (Q a c)) +
    (fderiv ℝ B (f x) (D b) (D c) (D a) + B (f x) (Q b c) (D a) +
    B (f x) (D c) (Q b a)) +
    (fderiv ℝ B (f x) (D c) (D a) (D b) + B (f x) (Q c a) (D b) +
    B (f x) (D a) (Q c b)) = 0
  rw [hsym b a, hsym c a, hsym c b]
  rw [hskew (f x) (hmap hx) (D b) (Q a c),
    hskew (f x) (hmap hx) (D c) (Q a b), hskew (f x) (hmap hx) (D a) (Q b c)]
  linarith only [hclosed (f x) (hmap hx) (D a) (D b) (D c)]

/-- Equivariance of the coordinate map on an open domain gives equivariance
of its differential and hence the same pulled-back form. -/
theorem pullback_covariant {U V : Set E} {f : E → E} {B : E → Form E}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hmap : MapsTo f U V)
    (L A : E ≃L[ℝ] E) (hL : MapsTo L U U)
    (heq : ∀ x ∈ U, f (L x) = A (f x))
    (hcov : ∀ y ∈ V, ∀ a b, B (A y) (A a) (A b) = B y a b)
    (x : E) (hx : x ∈ U) (a b : E) :
    pullback f B (L x) (L a) (L b) = pullback f B x a b := by
  have h1 := ((hf (L x) (hL hx)).differentiableAt (hU.mem_nhds (hL hx))).hasFDerivAt.comp x
    L.toContinuousLinearMap.hasFDerivAt
  have h2 := A.toContinuousLinearMap.hasFDerivAt.comp x
    ((hf x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hE : (f ∘ L) =ᶠ[𝓝 x] (A ∘ f) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy
  have hd := (h1.congr_of_eventuallyEq hE.symm).unique h2
  have hv (v : E) : fderiv ℝ f (L x) (L v) = A (fderiv ℝ f x v) :=
    DFunLike.congr_fun hd v
  rw [pullback_apply, pullback_apply, heq x hx, hv a, hv b]
  exact hcov (f x) (hmap hx) _ _

/-- Covariance also holds when the original action is nonlinear, using
its actual spatial derivative. -/
theorem pullback_covariant_nonlinear {U V : Set E} {f : E → E} {B : E → Form E}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hmap : MapsTo f U V)
    (L : E ≃L[ℝ] E) (A : E → E) (hL : MapsTo L U U)
    (hA : ∀ y ∈ V, DifferentiableAt ℝ A y)
    (heq : ∀ x ∈ U, f (L x) = A (f x))
    (hcov : ∀ y ∈ V, ∀ a b, B (A y) (fderiv ℝ A y a) (fderiv ℝ A y b) = B y a b)
    (x : E) (hx : x ∈ U) (a b : E) :
    pullback f B (L x) (L a) (L b) = pullback f B x a b := by
  have h1 := ((hf (L x) (hL hx)).differentiableAt (hU.mem_nhds (hL hx))).hasFDerivAt.comp x
    L.toContinuousLinearMap.hasFDerivAt
  have h2 := (hA (f x) (hmap hx)).hasFDerivAt.comp x
    ((hf x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hE : (f ∘ L) =ᶠ[𝓝 x] (A ∘ f) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy
  have hd := (h1.congr_of_eventuallyEq hE.symm).unique h2
  have hv (v : E) : fderiv ℝ f (L x) (L v) = fderiv ℝ A (f x) (fderiv ℝ f x v) :=
    DFunLike.congr_fun hd v
  rw [pullback_apply, pullback_apply, heq x hx, hv a, hv b]
  exact hcov (f x) (hmap hx) _ _

end CannasHarness.NativeEquivariantFormPullback

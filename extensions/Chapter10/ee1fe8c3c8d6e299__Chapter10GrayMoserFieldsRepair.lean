import CannasHarness.Chapter10GrayClosedStripRepair

/-! NEW narrow reconstruction: adapts and rechecks the available archived
Gray coordinate proofs against independently re-proved missing providers.
The historical source remains unchanged; this is a new module and does not
assert recovery of the missing Contact Darboux or Picard source files. -/

/-!
# The actual smooth horizontal field in the proof of Gray stability

Cannas da Silva, January 2006, printed pp. 59–60 / PDF pp. 67–68
(Theorem 10.5 proof). For the original compact-manifold theorem's
closed-strip hypotheses, solve the original contact Moser equation
on the actual tangent space, including all points and both endpoints.
Uniqueness identifies the local smooth solutions on every chart with
one global section. This stage does not construct the isotopy.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayMoserFieldsRepair

open Ch10GrayRankOneSolver
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch10GrayClosedStripRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two exact finite-dimensional equations in a spatial chart. -/
def SolvesPair (a δ : Dual E) (b : CovariantPairing E) (R X : E) : Prop :=
  a R = 1 ∧ (∀ v, b R v = 0) ∧ a X = 0 ∧
    ∀ v, b X v + δ v = δ R * a v

theorem solvesPair_unique {a δ : Dual E} {b : CovariantPairing E}
    {R R' X X' : E} (h : RegularPair a b) (h₁ : SolvesPair a δ b R X)
    (h₂ : SolvesPair a δ b R' X') :
    R = R' ∧ X = X' := by
  have hR (r : E) (hr : a r = 1) (hz : ∀ v, b r v = 0) : augment a b r = a := by
    apply ContinuousLinearMap.ext
    intro v
    rw [augment_apply,hr,hz v,one_mul,zero_add]
  have heR := (augment_injective h) ((hR R h₁.1 h₁.2.1).trans (hR R' h₂.1 h₂.2.1).symm)
  have hX (x r : E) (hx : a x = 0) (he : ∀ v, b x v + δ v = δ r * a v) :
      augment a b x = -δ + δ r • a := by
    apply ContinuousLinearMap.ext
    intro v
    rw [augment_apply,hx,zero_mul,add_zero]
    change b x v = -δ v + δ r * a v
    linarith only [he v]
  refine ⟨heR, augment_injective h ?_⟩
  rw [hX X R h₁.2.2.1 h₁.2.2.2,hX X' R' h₂.2.2.1 h₂.2.2.2,heR]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)

/-- The unmodified original equations on the tangent fibre at x.
In particular the time derivative is taken on that fixed fibre. -/
def NativeSolvesPair (α : ℝ → Form E M 1) (t : ℝ) (x : M)
    (R X : TangentSpace IE x) : Prop :=
  nativeCovector (α t) x R = 1 ∧
    (∀ v : TangentSpace IE x, Form.eval₂ (α t).exteriorDerivative x R v = 0) ∧
    nativeCovector (α t) x X = 0 ∧
    ∀ v : TangentSpace IE x, Form.eval₂ (α t).exteriorDerivative x X v +
      nativeTimeCovector α t x v =
      nativeTimeCovector α t x R * nativeCovector (α t) x v

/-- The book's time-dependent Moser and Reeb fields, smooth on the
closed strip in the actual spatial atlas. The definition places no
condition on the irrelevant chosen values outside [0,1]. -/
def NativeFieldSmoothOnTime (V : ℝ → (x : M) → TangentSpace IE x) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (fun q : ℝ × E ↦
      chartDerivative p ((chartAt E p).symm q.2) (V q.1 ((chartAt E p).symm q.2)))
    (I ×ˢ (chartAt E p).target)

/-- For a scalar no tangent-bundle coordinate change is needed. -/
def NativeScalarSmoothOnTime (κ : ℝ → M → ℝ) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ κ q.1 ((chartAt E p).symm q.2))
    (I ×ˢ (chartAt E p).target)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem coordinate_native_pair_iff (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α I) (p : M)
    {t : ℝ} (ht : t ∈ I) (hsm : (α t).IsSmooth)
    {y : E} (hy : y ∈ (chartAt E p).target) (R X : E) :
    SolvesPair (familyChartCovector α p (t,y))
      (stripTime (chartAt E p).target (familyChartCovector α p) (t,y))
      (stripExterior (chartAt E p).target (familyChartCovector α p) (t,y)) R X ↔
    NativeSolvesPair α t ((chartAt E p).symm y)
      (chartInverseDerivative p y R) (chartInverseDerivative p y X) := by
  let e := chartAt E p
  let x := e.symm y
  let B := chartInverseDerivative p y
  let a := familyChartCovector α p (t,y)
  let b := stripExterior e.target (familyChartCovector α p) (t,y)
  let δ := stripTime e.target (familyChartCovector α p) (t,y)
  have hA (v : E) : a v = nativeCovector (α t) x (B v) :=
    (chartCovector_eval (α t) p y v).trans (nativeCovector_eval (α t) x (B v)).symm
  have hD (v : E) : δ v = nativeTimeCovector α t x (B v) :=
    congrArg (fun L : Dual E ↦ L v) (familyChartTime_eq_native α hα p ht hy)
  have hB (u v : E) : b u v = Form.eval₂ (α t).exteriorDerivative x (B u) (B v) :=
    familyChartExterior_eq_native α hα p ht hsm hy u v
  have hsur : Function.Surjective B := by
    intro v
    refine ⟨chartDerivative p x v,?_⟩
    have h := chartDerivative_left_inv p (e.map_target hy) v
    have he : e x = y := e.right_inv hy
    change chartInverseDerivative p (e x) (chartDerivative p x v) = v at h
    rwa [he] at h
  change SolvesPair a δ b R X ↔ NativeSolvesPair α t x (B R) (B X)
  constructor
  · rintro ⟨hR,hR',hX,hX'⟩
    refine ⟨(hA R).symm.trans hR,?_,(hA X).symm.trans hX,?_⟩
    · intro v
      obtain ⟨u,hu⟩ := hsur v
      rw [← hu,← hB]
      exact hR' u
    · intro v
      obtain ⟨u,hu⟩ := hsur v
      rw [← hu,← hB,← hD,← hD,← hA]
      exact hX' u
  · rintro ⟨hR,hR',hX,hX'⟩
    refine ⟨(hA R).trans hR,?_,(hA X).trans hX,?_⟩
    · intro v
      rw [hB]
      exact hR' (B v)
    · intro v
      rw [hB,hD,hD,hA]
      exact hX' (B v)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem coordinate_regular (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (p : M) {t : ℝ} (ht : t ∈ I) (hc : Form.IsContactForm (α t))
    {y : E} (hy : y ∈ (chartAt E p).target) :
    RegularPair (familyChartCovector α p (t,y))
      (stripExterior (chartAt E p).target (familyChartCovector α p) (t,y)) := by
  rw [stripExterior_eq_slice (chartAt E p).open_target _ (familyChartCovector_contDiffOn α hα p) ht hy]
  exact chartCovector_contact_regular (α t) hc p hy

/-- The genuine smooth rank-one solver on the full spatial chart,
with derivatives of this very contact family, including t=0 and t=1. -/
theorem coordinate_smoothPair (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (hc : ∀ t ∈ I, Form.IsContactForm (α t)) (p : M) :
    ∃ R X : ℝ × E → E,
      ContDiffOn ℝ ∞ R (I ×ˢ (chartAt E p).target) ∧
      ContDiffOn ℝ ∞ X (I ×ˢ (chartAt E p).target) ∧
      ∀ z ∈ I ×ˢ (chartAt E p).target,
        SolvesPair (familyChartCovector α p z)
          (stripTime (chartAt E p).target (familyChartCovector α p) z)
          (stripExterior (chartAt E p).target (familyChartCovector α p) z) (R z) (X z) := by
  let U := (chartAt E p).target
  let a := familyChartCovector α p
  have ha := familyChartCovector_contDiffOn α hα p
  have hreg (z : ℝ × E) (hz : z ∈ I ×ˢ U) :
      RegularPair (a z) (stripExterior U a z) :=
    coordinate_regular α hα p hz.1 (hc z.1 hz.1) hz.2
  obtain ⟨R,X,hR,hX,hS,_⟩ := exists_smooth_unique_pair (I ×ˢ U) a
    (stripTime U a) (stripExterior U a) ha
    (stripExterior_contDiffOn (chartAt E p).open_target a ha)
    (stripTime_contDiffOn (chartAt E p).open_target a ha) hreg
  exact ⟨R,X,hR,hX,hS⟩

private theorem nativePair_exists (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (hc : ∀ t ∈ I, Form.IsContactForm (α t)) {t : ℝ} (ht : t ∈ I) (x : M) :
    ∃ R X : TangentSpace IE x, NativeSolvesPair α t x R X := by
  let e := chartAt E x
  let y := e x
  have hx : x ∈ e.source := mem_chart_source E x
  have hy : y ∈ e.target := e.map_source hx
  obtain ⟨R,X,_,_,h⟩ := coordinate_smoothPair α hα hc x
  let rr : E := chartInverseDerivative x y (R (t,y))
  let vv : E := chartInverseDerivative x y (X (t,y))
  have hP : NativeSolvesPair α t (e.symm y) rr vv :=
    (coordinate_native_pair_iff α hα x ht (hc t ht).1 hy (R (t,y)) (X (t,y))).mp
      (h (t,y) ⟨ht,hy⟩)
  exact ⟨rr,vv,(congrArg (fun m : M ↦ NativeSolvesPair α t m rr vv) (e.left_inv hx)).mp hP⟩

/-- A single intrinsic, uniquely determined horizontal field and its
correct scalar on the entire original compact-time family. -/
theorem gray_moser_fields (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (hc : ∀ t ∈ I, Form.IsContactForm (α t)) :
    ∃ R X : ℝ → (x : M) → TangentSpace IE x, ∃ κ : ℝ → M → ℝ,
      NativeFieldSmoothOnTime R ∧ NativeFieldSmoothOnTime X ∧
      NativeScalarSmoothOnTime (E := E) κ ∧
      (∀ t ∈ I, ∀ x : M, NativeSolvesPair α t x (R t x) (X t x)) ∧
      κ = fun t x ↦ nativeTimeCovector α t x (R t x) := by
  classical
  let R : ℝ → (x : M) → TangentSpace IE x := fun t x ↦
    if ht : t ∈ I then Classical.choose (nativePair_exists α hα hc ht x) else (0 : E)
  let X : ℝ → (x : M) → TangentSpace IE x := fun t x ↦
    if ht : t ∈ I then Classical.choose (Classical.choose_spec (nativePair_exists α hα hc ht x)) else (0 : E)
  let κ : ℝ → M → ℝ := fun t x ↦ nativeTimeCovector α t x (R t x)
  have hN (t : ℝ) (ht : t ∈ I) (x : M) : NativeSolvesPair α t x (R t x) (X t x) := by
    simpa only [R,X,dif_pos ht] using
      Classical.choose_spec (Classical.choose_spec (nativePair_exists α hα hc ht x))
  have hlocal (p : M) :
      ∃ r v : ℝ × E → E,
        ContDiffOn ℝ ∞ r (I ×ˢ (chartAt E p).target) ∧
        ContDiffOn ℝ ∞ v (I ×ˢ (chartAt E p).target) ∧
        ∀ q ∈ I ×ˢ (chartAt E p).target,
          let x := (chartAt E p).symm q.2
          chartDerivative (E := E) p x (show E from R q.1 x) = r q ∧ chartDerivative (E := E) p x (show E from X q.1 x) = v q := by
    obtain ⟨r,v,hrs,hvs,hS⟩ := coordinate_smoothPair α hα hc p
    refine ⟨r,v,hrs,hvs,?_⟩
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    let e := chartAt E p
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    have he : e x = y := e.right_inv hy
    have hInv (w : E) : chartInverseDerivative p y (chartDerivative p x w) = w := by
      have h := chartDerivative_left_inv p hx w
      change chartInverseDerivative p (e x) (chartDerivative p x w) = w at h
      simpa only [he] using h
    have hQ :=
      coordinate_native_pair_iff α hα p ht (hc t ht).1 hy
        (chartDerivative (E := E) p x (show E from R t x)) (chartDerivative (E := E) p x (show E from X t x))
    have hP := hQ.mpr (by rw [hInv,hInv]; exact hN t ht x)
    exact solvesPair_unique (coordinate_regular α hα p ht (hc t ht) hy)
      hP (hS (t,y) ⟨ht,hy⟩)
  refine ⟨R,X,κ,?_,?_,?_,hN,rfl⟩
  · intro p
    obtain ⟨r,v,hr,_,h⟩ := hlocal p
    exact hr.congr fun q hq ↦ (h q hq).1
  · intro p
    obtain ⟨r,v,_,hv,h⟩ := hlocal p
    exact hv.congr fun q hq ↦ (h q hq).2
  · intro p
    obtain ⟨r,v,hr,_,h⟩ := hlocal p
    have hD := stripTime_contDiffOn (chartAt E p).open_target (familyChartCovector α p)
      (familyChartCovector_contDiffOn α hα p)
    refine (hD.clm_apply hr).congr ?_
    rintro ⟨t,y⟩ hty
    let e := chartAt E p
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hty.2
    have he : e x = y := e.right_inv hty.2
    have hInv := chartDerivative_left_inv p hx (R t x)
    change chartInverseDerivative p (e x) (chartDerivative (E := E) p x (show E from R t x)) = R t x at hInv
    rw [he] at hInv
    have hxy : chartDerivative (E := E) p x (show E from R t x) = r (t,y) := (h (t,y) hty).1
    change nativeTimeCovector α t x (R t x) =
      stripTime e.target (familyChartCovector α p) (t,y) (r (t,y))
    rw [← hxy,familyChartTime_eq_native α hα p hty.1 hty.2]
    exact congrArg (nativeTimeCovector α t x) hInv.symm

end CannasHarness.Smooth.Ch10GrayMoserFieldsRepair

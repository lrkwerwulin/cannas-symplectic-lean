import CannasHarness.Chapter08CoisotropicTangentProjector
import CannasHarness.Chapter08RelativeNativeFirstJet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeCoisotropicLinear
open Ch08CoisotropicRelativeAlgebra Ch08CoisotropicRelativeOperators Ch08CoisotropicTangentProjector
open Ch13RawTwoFormPairing Ch09NativeNormalFiber Ch09NormalChartData
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The ACTUAL native metric covector operator in the original tangent fiber. -/
def nativeMetric (g : SmoothRiemannianMetric E M) (q : M) : Pairing E :=
  (((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap).comp
    (show LinearMap.BilinForm ℝ E from (g.metric q).bilinear)).toContinuousLinearMap

def nativeFlat (w : SymplecticForm E M) (q : M) : Pairing E :=
  twoFormFlat (show TwoForm E from w.form q)

def nativeD (S : ClosedSubmanifold F N E M) (p : N) : F→L[ℝ]E := mfderiv IF IE S.inclusion p

def nativeP (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) : E→L[ℝ]E :=
  tangentProj (nativeMetric g (S.inclusion p)) (nativeD S p)

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem nativeFlat_eval (w : SymplecticForm E M) (q : M) (u v : E) :
    nativeFlat w q u v = Form.eval₂ w.form q u v := twoFormFlat_apply _ u v

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem nativeFlat_skew (w : SymplecticForm E M) (q : M) (u v : E) :
    nativeFlat w q u v = -nativeFlat w q v u := by
  rw [nativeFlat_eval,nativeFlat_eval]
  exact twoForm_swap _ u v

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem nativeFlat_invertible (w : SymplecticForm E M) (q : M) : (nativeFlat w q).IsInvertible := by
  apply pairing_isInvertible
  intro u hu
  exact w.isSymplectic.2.2 q u (fun v => (nativeFlat_eval w q u v).symm.trans (hu v))

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem nativeMetric_positive (g : SmoothRiemannianMetric E M) (q : M) :
    ∀ v : E,v≠0→0<nativeMetric g q v v := by
  intro v hv
  exact (g.metric q).positive v hv

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem nativeP_range (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (v : E) : nativeP S g p v ∈ tangentImage S p := tangentProj_range _ _ v

omit [T2Space M] in
theorem nativeP_fixed (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (v : E) (hv : v∈tangentImage S p) : nativeP S g p v=v :=
  tangentProj_fixed (nativeMetric g (S.inclusion p)) (nativeD S p)
    (nativeMetric_positive g (S.inclusion p)) (S.closedEmbedding.1.2 p) v hv

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem native_pullback_eval (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (p : N) (u v : F) :
    (Form.pullback (E := F) S.inclusion w.form : Form F N 2) p ![u,v]=
      Form.eval₂ w.form (S.inclusion p) (nativeD S p u) (nativeD S p v) := by
  change w.form (S.inclusion p) (fun j : Fin 2 => (nativeD S p) ((![u,v] : Fin 2→F) j))=
    w.form (S.inclusion p) ![nativeD S p u,nativeD S p v]
  congr 1
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem native_restriction_equal (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) :
    ∀ u∈tangentImage S p,∀ v∈tangentImage S p,
      nativeFlat w₀ (S.inclusion p) u v = nativeFlat w₁ (S.inclusion p) u v := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  have hh := congrArg (fun α : Form F N 2 => α p ![u,v]) h
  rw [native_pullback_eval S w₀ p u v,native_pullback_eval S w₁ p u v] at hh
  rw [nativeFlat_eval,nativeFlat_eval]
  exact hh

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem native_coisotropic (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hc : IsCoisotropicSubmanifold S w) (p : N) :
    ∀ u : E,(∀ v∈tangentImage S p,nativeFlat w (S.inclusion p) u v=0)→u∈tangentImage S p := by
  intro u hu
  exact hc p u (fun v hv => (nativeFlat_eval w (S.inclusion p) u v).symm.trans (hu v hv))

/-- Canonical ACTUAL native symplectic first jet, identity on TX,
constructed without a characteristic-kernel frame or a chosen Witt extension. -/
def relative (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) : E≃L[ℝ]E :=
  relativeEquiv (nativeFlat w₀ (S.inclusion p)) (nativeFlat w₁ (S.inclusion p))
    (nativeP S g p) (tangentImage S p)
    (nativeFlat_invertible w₀ _) (nativeFlat_invertible w₁ _)
    (nativeFlat_skew w₀ _) (nativeFlat_skew w₁ _)
    (nativeP_range S g p) (nativeP_fixed S g p)
    (native_restriction_equal S w₀ w₁ hr p) (native_coisotropic S w₀ hc p)

omit [T2Space M] in
theorem relative_map (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) :
    (relative S g w₀ w₁ hc hr p).toContinuousLinearMap=
      relativeMap (nativeFlat w₀ (S.inclusion p)) (nativeFlat w₁ (S.inclusion p)) (nativeP S g p) :=
  relativeEquiv_map _ _ _ _ _ _ _ _ _ _ _ _

omit [T2Space M] in
theorem relative_fixes_tangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) (u : F) :
    relative S g w₀ w₁ hc hr p (nativeD S p u)=nativeD S p u := by
  change (relative S g w₀ w₁ hc hr p).toContinuousLinearMap (nativeD S p u)=_
  rw [relative_map]
  exact relativeMap_fixed _ _ _ _ (nativeFlat_invertible w₁ _) (nativeFlat_skew w₀ _)
    (nativeFlat_skew w₁ _) (nativeP_range S g p) (nativeP_fixed S g p)
    (native_restriction_equal S w₀ w₁ hr p) _ ⟨u,rfl⟩

omit [T2Space M] in
theorem relative_preserves (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) (u v : E) :
    Form.eval₂ w₁.form (S.inclusion p) (relative S g w₀ w₁ hc hr p u)
      (relative S g w₀ w₁ hc hr p v)=Form.eval₂ w₀.form (S.inclusion p) u v := by
  rw [←nativeFlat_eval,←nativeFlat_eval]
  change nativeFlat w₁ (S.inclusion p)
    ((relative S g w₀ w₁ hc hr p).toContinuousLinearMap u)
    ((relative S g w₀ w₁ hc hr p).toContinuousLinearMap v)=_
  rw [relative_map]
  exact relativeMap_preserves _ _ _ _ (nativeFlat_invertible w₀ _) (nativeFlat_invertible w₁ _)
    (nativeFlat_skew w₀ _) (nativeFlat_skew w₁ _) (nativeP_range S g p) (nativeP_fixed S g p)
    (native_restriction_equal S w₀ w₁ hr p) (native_coisotropic S w₀ hc p) u v

#print axioms nativeFlat_invertible
#print axioms nativeP_range
#print axioms nativeP_fixed
#print axioms native_restriction_equal
#print axioms native_coisotropic
#print axioms relative_map
#print axioms relative_fixes_tangent
#print axioms relative_preserves
end CannasHarness.Smooth.Ch08NativeCoisotropicLinear

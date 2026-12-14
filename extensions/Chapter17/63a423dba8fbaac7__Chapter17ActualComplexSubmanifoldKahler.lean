import CannasHarness.Chapter17ActualAnalyticPullbackClosedForm
import CannasHarness.Chapter17ActualKahlerSplitHermitian

/-! A genuinely analytic immersion inherits the ambient Kähler tensor.
The source complex atlas and the actual map are supplied, not replaced
by a constructed atlas or by a hypothetical invariant subspace. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualAnalyticPullback

open CannasHarness.Ch17ActualKahlerProduct

section Immersion

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

local notation "FC" => 𝓘(ℂ,F)
local notation "EC" => 𝓘(ℂ,E)
local notation "FR" => 𝓘(ℝ,F)
local notation "ER" => 𝓘(ℝ,E)

omit [CompleteSpace F] in
theorem analyticMap_mfderiv_actual_J {i : N → M} (hi : ContMDiff FC EC ω i)
    (p : N) (u : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    D (tangentJ p u) = tangentJ (i p) (D u) :=
  analyticMap_native_mfderiv_preserves_complex_scalars hi p Complex.I u

variable [IsManifold 𝓘(ℂ,F) ω N]

/-- No closed image, properness, global embedding, or compactness is used. -/
def nativeKahlerAnalyticPullback (K : NativeKahlerTensor E M) (i : N → M)
    (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    NativeKahlerTensor F N := by
  letI : IsManifold EC ω M := K.complexAtlas
  letI : IsManifold ER ∞ M := nativeRealManifoldOfComplex
  letI : IsManifold FR ∞ N := nativeRealManifoldOfComplex
  have hiR : ContMDiff FR ER ∞ i := analyticMap_native_real_smooth hi
  let A : NativePairing F N := nativeImmersionPullback (E:=E) (F:=F) i K.omega
  have hSC : NativeChartSmooth A ∧ NativeChartClosed A :=
    nativeImmersionPullback_smooth_closed (E:=E) (F:=F) hiR K.omega K.smooth K.closed K.skew
  refine ⟨inferInstance,A,hSC.1,hSC.2,?_,?_,?_⟩
  · intro p u v
    let D : F →L[ℝ] E := mfderiv FR ER i p
    change K.omega (i p) (D u) (D v) = -K.omega (i p) (D v) (D u)
    exact K.skew (i p) (D u) (D v)
  · intro p u v
    let D : F →L[ℝ] E := mfderiv FR ER i p
    change K.omega (i p) (D (tangentJ p u)) (D (tangentJ p v)) = K.omega (i p) (D u) (D v)
    have hJ (w : TangentSpace FR p) : D (tangentJ p w) = tangentJ (i p) (D w) :=
      analyticMap_mfderiv_actual_J hi p w
    rw [hJ,hJ]
    exact K.J_invariant (i p) (D u) (D v)
  · intro p u hu
    let D : F →L[ℝ] E := mfderiv FR ER i p
    have hDinj : Injective D := analyticImmersion_native_real_injective hi p (hinj p)
    have hDu : D u ≠ 0 := fun hz => hu (hDinj (hz.trans D.map_zero.symm))
    change 0 < K.omega (i p) (D u) (D (tangentJ p u))
    have hJ : D (tangentJ p u) = tangentJ (i p) (D u) := analyticMap_mfderiv_actual_J hi p u
    rw [hJ]
    exact K.positive (i p) (D u) hDu

theorem nativeKahlerAnalyticPullback_omega (K : NativeKahlerTensor E M) (i : N → M)
    (hi : ContMDiff FC EC ω i) (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E))
    (p : N) (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    (nativeKahlerAnalyticPullback K i hi hinj).omega p u v = K.omega (i p) (D u) (D v) := rfl

theorem nativeKahlerAnalyticPullback_gram (K : NativeKahlerTensor E M) (i : N → M)
    (hi : ContMDiff FC EC ω i) (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E))
    (p : N) (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    (nativeKahlerAnalyticPullback K i hi hinj).gram p u v = K.gram (i p) (D u) (D v) := by
  let D : F →L[ℝ] E := mfderiv FR ER i p
  change K.omega (i p) (D u) (D (tangentJ p v)) = K.omega (i p) (D u) (tangentJ (i p) (D v))
  have hJ : D (tangentJ p v) = tangentJ (i p) (D v) := analyticMap_mfderiv_actual_J hi p v
  rw [hJ]

theorem nativeKahlerAnalyticPullback_hermitian (K : NativeKahlerTensor E M) (i : N → M)
    (hi : ContMDiff FC EC ω i) (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E))
    (p : N) (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    (nativeKahlerAnalyticPullback K i hi hinj).hermitian p u v = K.hermitian (i p) (D u) (D v) := by
  apply Complex.ext
  · exact nativeKahlerAnalyticPullback_gram K i hi hinj p u v
  · exact nativeKahlerAnalyticPullback_omega K i hi hinj p u v

end Immersion

section ActualSubtype

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [TopologicalSpace M] [ChartedSpace E M]
  {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ω S]

/-- The exact subtype and its given complex atlas, with the literal analytic
inclusion as the supplied complex immersion. -/
def originalComplexSubmanifoldKahler (K : NativeKahlerTensor E M)
    (hι : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (Subtype.val : S → M) p : F →L[ℂ] E)) :
    NativeKahlerTensor F S :=
  nativeKahlerAnalyticPullback K Subtype.val hι hinj

theorem originalComplexSubmanifoldKahler_literal_hermitian (K : NativeKahlerTensor E M)
    (hι : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (Subtype.val : S → M) p : F →L[ℂ] E))
    (p : S) (u v : TangentSpace 𝓘(ℝ,F) p) :
    let D : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (Subtype.val : S → M) p
    (originalComplexSubmanifoldKahler K hι hinj).hermitian p u v =
      K.hermitian p.val (D u) (D v) :=
  nativeKahlerAnalyticPullback_hermitian K Subtype.val hι hinj p u v

end ActualSubtype

#print axioms analyticMap_mfderiv_actual_J
#print axioms nativeKahlerAnalyticPullback
#print axioms nativeKahlerAnalyticPullback_omega
#print axioms nativeKahlerAnalyticPullback_gram
#print axioms nativeKahlerAnalyticPullback_hermitian
#print axioms originalComplexSubmanifoldKahler
#print axioms originalComplexSubmanifoldKahler_literal_hermitian

end CannasHarness.Ch17ActualAnalyticPullback

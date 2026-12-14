import CannasHarness.Chapter17ActualKahlerProductChartTensor

/-! An actual positive Kähler tensor on the original product manifold.
Its smooth symmetric Gram tensor uses the actual chart complex structure.
The product Hermitian pairing is literally the sum in the two slots. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace CannasHarness.Ch17ActualKahlerProduct

/-- Native chartwise Kähler data, without importing a stock Riemannian structure.
The complex analytic and real smooth atlases are the same atlas (scalar restriction is proved). -/
structure NativeKahlerTensor (E M : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  complexAtlas : IsManifold 𝓘(ℂ,E) ω M
  omega : NativePairing E M
  smooth : NativeChartSmooth omega
  closed : NativeChartClosed omega
  skew (p : M) (u v : TangentSpace 𝓘(ℝ,E) p) : omega p u v = -omega p v u
  J_invariant (p : M) (u v : TangentSpace 𝓘(ℝ,E) p) :
    omega p (tangentJ p u) (tangentJ p v) = omega p u v
  positive (p : M) (u : TangentSpace 𝓘(ℝ,E) p) (hu : u ≠ 0) :
    0 < omega p u (tangentJ p u)

section Factor

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)

theorem NativeKahlerTensor.alternating (K : NativeKahlerTensor E M) (p : M)
    (u : TangentSpace IR p) : K.omega p u u = 0 := by
  linarith [K.skew p u u]

theorem NativeKahlerTensor.nondegenerate (K : NativeKahlerTensor E M) (p : M)
    (u : TangentSpace IR p) (hu : ∀ v, K.omega p u v = 0) :
    u = 0 := by
  by_contra h0
  have h := K.positive p u h0
  rw [hu] at h
  exact (lt_irrefl 0) h

theorem NativeKahlerTensor.nonnegative (K : NativeKahlerTensor E M) (p : M)
    (u : TangentSpace IR p) :
    0 ≤ K.omega p u (tangentJ p u) := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (K.positive p u hu).le

def NativeKahlerTensor.gram (K : NativeKahlerTensor E M) : NativePairing E M := fun p =>
  let ωp : RealPairing E := K.omega p
  show RealPairing E from ωp.bilinearComp (ContinuousLinearMap.id ℝ E) (modelJ E)

theorem NativeKahlerTensor.gram_eval (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) :
    K.gram p u v = K.omega p u (tangentJ p v) := rfl

theorem NativeKahlerTensor.gram_positive (K : NativeKahlerTensor E M) (p : M)
    (u : TangentSpace IR p) (hu : u ≠ 0) :
    0 < K.gram p u u := K.positive p u hu

theorem NativeKahlerTensor.gram_symm (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) :
    K.gram p u v = K.gram p v u := by
  change K.omega p u (tangentJ p v) = K.omega p v (tangentJ p u)
  calc
    _ = -K.omega p (tangentJ p v) u := K.skew p u (tangentJ p v)
    _ = K.omega p (tangentJ p v) (-u) := ((K.omega p (tangentJ p v)).map_neg u).symm
    _ = K.omega p (tangentJ p v) (tangentJ p (tangentJ p u)) := by rw [tangentJ_sq]
    _ = _ := K.J_invariant p v (tangentJ p u)

theorem NativeKahlerTensor.gram_J_invariant (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) :
    K.gram p (tangentJ p u) (tangentJ p v) = K.gram p u v :=
  K.J_invariant p u (tangentJ p v)

def NativeKahlerTensor.hermitian (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) : ℂ :=
  ⟨K.gram p u v,K.omega p u v⟩

theorem NativeKahlerTensor.hermitian_conj (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) :
    conj (K.hermitian p v u) = K.hermitian p u v := by
  apply Complex.ext
  · exact K.gram_symm p v u
  · exact (K.skew p u v).symm

theorem NativeKahlerTensor.hermitian_J (K : NativeKahlerTensor E M) (p : M)
    (u v : TangentSpace IR p) :
    K.hermitian p (tangentJ p u) v = -Complex.I * K.hermitian p u v ∧
    K.hermitian p u (tangentJ p v) = Complex.I * K.hermitian p u v := by
  constructor
  · apply Complex.ext
    · simpa [NativeKahlerTensor.hermitian,NativeKahlerTensor.gram_eval,Complex.mul_re]
        using K.J_invariant p u v
    · have h := K.skew p (tangentJ p u) v
      rw [← K.gram_eval p v u,K.gram_symm p v u] at h
      simpa [NativeKahlerTensor.hermitian,Complex.mul_im] using h
  · apply Complex.ext
    · rw [show (K.hermitian p u (tangentJ p v)).re = K.omega p u (tangentJ p (tangentJ p v)) from rfl,
        tangentJ_sq, map_neg]
      simp [NativeKahlerTensor.hermitian,Complex.mul_re]
    · simp [NativeKahlerTensor.hermitian,NativeKahlerTensor.gram_eval,Complex.mul_im]

theorem NativeKahlerTensor.gram_chart_exact [CompleteSpace E] (K : NativeKahlerTensor E M)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) :
    nativeChartPairing K.gram a z =
      pairingPullbackL (ContinuousLinearMap.id ℝ E) (modelJ E) (nativeChartPairing K.omega a z) := by
  letI : IsManifold 𝓘(ℂ,E) ω M := K.complexAtlas
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  let C := chartAt E a
  let p := C.symm z
  let D : E →L[ℝ] E := mfderiv IR IR C.symm z
  let R : E →L[ℝ] E := mfderiv IR IR C p
  have he := mdifferentiable_chart (I:=IR) a
  have hp : p ∈ C.source := C.map_target hz
  have hInv (w : E) : R (D w) = w :=
    congrArg (fun D' : E →L[ℝ] E => D' w)
      (show R.comp D = ContinuousLinearMap.id ℝ E from he.comp_symm_deriv hz)
  have hJ (w : E) : tangentJ p (D w) = D (modelJ E w) := by
    have hRi : Injective R := he.mfderiv_injective hp
    apply hRi
    have hcom : R (tangentJ p (D w)) = modelJ E (R (D w)) :=
      tangentJ_actual_chart (ChartedSpace.chart_mem_atlas a) hp (D w)
    rw [hcom,hInv,hInv]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change K.omega p (D u) (tangentJ p (D v)) = K.omega p (D u) (D (modelJ E v))
  rw [hJ]

theorem NativeKahlerTensor.gram_smooth [CompleteSpace E] (K : NativeKahlerTensor E M) :
    NativeChartSmooth K.gram := by
  intro a
  let L : RealPairing E →L[ℝ] RealPairing E := pairingPullbackL (ContinuousLinearMap.id ℝ E) (modelJ E)
  have hL : ContDiff ℝ ∞ (L : RealPairing E → RealPairing E) := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=RealPairing E) (F:=RealPairing E) (n:=∞) L
  have h : ContDiffOn ℝ ∞ (L ∘ nativeChartPairing K.omega a) (chartAt E a).target :=
    ContDiff.comp_contDiffOn hL (K.smooth a)
  exact h.congr (K.gram_chart_exact a)

end Factor

section Product

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

def nativeProductKahler (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) :
    NativeKahlerTensor (E × F) (M × N) := by
  letI : IsManifold 𝓘(ℂ,E) ω M := K.complexAtlas
  letI : IsManifold 𝓘(ℂ,F) ω N := L.complexAtlas
  refine ⟨nativeComplexProductManifold,nativeProductPairing K.omega L.omega,
    nativeProductPairing_smooth _ _ K.smooth L.smooth,
    nativeProductPairing_closed _ _ K.smooth L.smooth K.closed L.closed,?_,?_,?_⟩
  · intro p u v
    let x : E × F := u
    let y : E × F := v
    change nativeProductPairing K.omega L.omega p x y = -nativeProductPairing K.omega L.omega p y x
    rw [nativeProductPairing_eval,nativeProductPairing_eval,
      K.skew p.1 x.1 y.1,L.skew p.2 x.2 y.2]
    abel
  · intro p u v
    let u' : E × F := u
    let v' : E × F := v
    change nativeProductPairing K.omega L.omega p (tangentJ p u') (tangentJ p v') =
      nativeProductPairing K.omega L.omega p u' v'
    rw [nativeProductJ_split p u',nativeProductJ_split p v',nativeProductPairing_eval,
      nativeProductPairing_eval]
    exact congrArg₂ (·+·) (K.J_invariant p.1 u'.1 v'.1) (L.J_invariant p.2 u'.2 v'.2)
  · intro p u hu
    let v : E × F := u
    have hv : v ≠ 0 := hu
    change 0 < nativeProductPairing K.omega L.omega p v (tangentJ p v)
    rw [nativeProductJ_split p v,nativeProductPairing_eval]
    by_cases hx : v.1 = 0
    · have hy : v.2 ≠ 0 := fun h => hv (Prod.ext hx h)
      exact add_pos_of_nonneg_of_pos (K.nonnegative p.1 v.1) (L.positive p.2 v.2 hy)
    · exact add_pos_of_pos_of_nonneg (K.positive p.1 v.1 hx) (L.nonnegative p.2 v.2)

theorem nativeProductKahler_omega_exact (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N)
    (p : M × N) (u v : E × F) :
    (nativeProductKahler K L).omega p u v = K.omega p.1 u.1 v.1 + L.omega p.2 u.2 v.2 := by
  letI : IsManifold 𝓘(ℂ,E) ω M := K.complexAtlas
  letI : IsManifold 𝓘(ℂ,F) ω N := L.complexAtlas
  exact nativeProductPairing_eval K.omega L.omega p u v

theorem nativeProductKahler_gram_exact (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N)
    (p : M × N) (u v : E × F) :
    (nativeProductKahler K L).gram p u v = K.gram p.1 u.1 v.1 + L.gram p.2 u.2 v.2 := by
  change (nativeProductKahler K L).omega p u (tangentJ p v) =
    K.omega p.1 u.1 (tangentJ p.1 v.1) + L.omega p.2 u.2 (tangentJ p.2 v.2)
  rw [nativeProductJ_split p v,nativeProductKahler_omega_exact]

theorem nativeProductKahler_hermitian_exact (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N)
    (p : M × N) (u v : E × F) :
    (nativeProductKahler K L).hermitian p u v =
      K.hermitian p.1 u.1 v.1 + L.hermitian p.2 u.2 v.2 := by
  apply Complex.ext
  · exact nativeProductKahler_gram_exact K L p u v
  · exact nativeProductKahler_omega_exact K L p u v

end Product

#print axioms NativeKahlerTensor.alternating
#print axioms NativeKahlerTensor.nondegenerate
#print axioms NativeKahlerTensor.nonnegative
#print axioms NativeKahlerTensor.gram_positive
#print axioms NativeKahlerTensor.gram_symm
#print axioms NativeKahlerTensor.gram_J_invariant
#print axioms NativeKahlerTensor.hermitian_conj
#print axioms NativeKahlerTensor.hermitian_J
#print axioms NativeKahlerTensor.gram_chart_exact
#print axioms NativeKahlerTensor.gram_smooth
#print axioms nativeProductKahler
#print axioms nativeProductKahler_omega_exact
#print axioms nativeProductKahler_gram_exact
#print axioms nativeProductKahler_hermitian_exact

end CannasHarness.Ch17ActualKahlerProduct

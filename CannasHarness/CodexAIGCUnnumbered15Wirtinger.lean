import CannasHarness.CodexAIGCChapter14Cotangent
import CannasHarness.CodexAIGCUnnumbered15ChartCR

/-! Cannas da Silva, §15.3, printed p. 87, PDF 95 blocks b007 and b009.
The Wirtinger formulas use the real derivative and the actual cotangent
projections, with the basis covectors implemented as continuous maps. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold ComplexConjugate

namespace CannasHarness.Smooth

abbrev Ch15Chart (n : ℕ) := EuclideanSpace ℂ (Fin n)

namespace Ch15Wirtinger

variable {n : ℕ}
local notation "C" => Ch15Chart n

/-- The standard tangent vector in the x-direction. -/
def tangentX (j : Fin n) : C := EuclideanSpace.single j 1

/-- The standard complex structure on the real model of the chart. -/
def mulI : C →L[ℝ] C := Complex.I • ContinuousLinearMap.id ℝ C

/-- The actual chart covectors dz_j and d(zbar)_j. -/
def dz (j : Fin n) : C →L[ℝ] ℂ :=
  (EuclideanSpace.proj j : C →L[ℂ] ℂ).restrictScalars ℝ

def dzbar (j : Fin n) : C →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (dz j)

/-- The real coordinate covectors, included into the complex coefficient field. -/
def dx (j : Fin n) : C →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (dz j))

def dy (j : Fin n) : C →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (dz j))

@[simp] theorem dz_apply (j : Fin n) (v : C) : dz j v = v j := rfl
@[simp] theorem dzbar_apply (j : Fin n) (v : C) : dzbar j v = conj (v j) := rfl
@[simp] theorem dx_apply (j : Fin n) (v : C) : dx j v = ((v j).re : ℂ) := rfl
@[simp] theorem dy_apply (j : Fin n) (v : C) : dy j v = ((v j).im : ℂ) := rfl

theorem dz_eq_dx_add_i_dy (j : Fin n) : dz j = dx j + Complex.I • dy j := by
  ext v
  change v j = ((v j).re : ℂ) + Complex.I * ((v j).im : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem dzbar_eq_dx_sub_i_dy (j : Fin n) : dzbar j = dx j - Complex.I • dy j := by
  ext v
  change conj (v j) = ((v j).re : ℂ) - Complex.I * ((v j).im : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem realCoordinateExpansion (v : C) :
    (∑ j, ((v j).re • tangentX j + (v j).im • (Complex.I • tangentX j))) = v := by
  have h (j : Fin n) :
      (v j).re • tangentX j + (v j).im • (Complex.I • tangentX j) =
        v j • tangentX j := by
    have hz : (((v j).re : ℂ) + ((v j).im : ℂ) • Complex.I) = v j := by
      apply Complex.ext <;> simp [smul_eq_mul]
    rw [← smul_assoc, ← Complex.coe_smul, ← Complex.coe_smul, ← add_smul, hz]
  simp_rw [h, tangentX, ← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v

/-- The first expansion in block b007, for any real continuous covector. -/
theorem realCovectorExpansion (L : C →L[ℝ] ℂ) :
    L = ∑ j, ((L (tangentX j)) • dx j +
      (L (Complex.I • tangentX j)) • dy j) := by
  ext v
  have h := congrArg (fun w : C => L w) (realCoordinateExpansion v)
  simp only [map_sum, map_add, map_smul] at h
  rw [← h]
  simp only [sum_apply, add_apply,
    smul_apply, dx_apply, dy_apply, smul_eq_mul, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The projections and both Wirtinger coefficient sums use the same real
covector; the minus sign on the dzbar basis is built into conjugation. -/
theorem projectedCovectorExpansions (L : C →L[ℝ] ℂ) :
    ch14CotangentTen mulI L =
      ∑ j, ((L (tangentX j) - Complex.I * L (Complex.I • tangentX j))/2) • dz j ∧
    ch14CotangentZeroOne mulI L =
      ∑ j, ((L (tangentX j) + Complex.I * L (Complex.I • tangentX j))/2) • dzbar j := by
  have hJ (v : C) : mulI (mulI v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  constructor
  · let P := ch14CotangentTen mulI L
    have hp := (ch14CotangentType_mem mulI Complex.I P).1 (ch14CotangentTen_mem mulI hJ L)
    ext v
    have hv := congrArg (fun F : C →L[ℝ] ℂ => F v) (realCovectorExpansion P)
    change P v = _
    rw [hv]
    simp only [sum_apply, add_apply,
      smul_apply, dx_apply, dy_apply, dz_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hpi : P (Complex.I • tangentX j) = Complex.I * P (tangentX j) :=
      hp (tangentX j)
    rw [hpi]
    have hpj : P (tangentX j) = (L (tangentX j) - Complex.I * L (Complex.I • tangentX j))/2 :=
      ch14CotangentTen_apply _ _ _
    rw [hpj]
    have hz : v j = ((v j).re : ℂ) + Complex.I * ((v j).im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    conv_rhs => rw [hz]
    ring
  · let P := ch14CotangentZeroOne mulI L
    have hp := (ch14CotangentType_mem mulI (-Complex.I) P).1 (ch14CotangentZeroOne_mem mulI hJ L)
    ext v
    have hv := congrArg (fun F : C →L[ℝ] ℂ => F v) (realCovectorExpansion P)
    change P v = _
    rw [hv]
    simp only [sum_apply, add_apply,
      smul_apply, dx_apply, dy_apply, dzbar_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hpi : P (Complex.I • tangentX j) = -Complex.I * P (tangentX j) :=
      hp (tangentX j)
    rw [hpi]
    have hpj : P (tangentX j) = (L (tangentX j) + Complex.I * L (Complex.I • tangentX j))/2 :=
      ch14CotangentZeroOne_apply _ _ _
    rw [hpj]
    have hz : conj (v j) = ((v j).re : ℂ) - Complex.I * ((v j).im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hz]
    ring

/-- §15.3, block b009: both operators in the actual coordinate model, using
the pre-existing textbook definitions of ∂/∂z_j and ∂/∂zbar_j. -/
theorem coordinateWirtingerProjections (b : C → ℂ) (z : C) :
    ch14CotangentTen mulI (fderiv ℝ b z) = ∑ j, dzCoordinate b z j • dz j ∧
    ch14CotangentZeroOne mulI (fderiv ℝ b z) =
      ∑ j, dConjugateZCoordinate b z j • dzbar j := by
  simpa only [dzCoordinate, dConjugateZCoordinate, tangentX] using
    projectedCovectorExpansions (fderiv ℝ b z)

/-- §15.3, block b007: the full differential in the dz,dzbar basis. -/
theorem coordinateWirtingerDerivative (b : C → ℂ) (z : C) :
    fderiv ℝ b z =
      (∑ j, dzCoordinate b z j • dz j) + ∑ j, dConjugateZCoordinate b z j • dzbar j := by
  obtain ⟨h₁, h₂⟩ := coordinateWirtingerProjections b z
  rw [← h₁, ← h₂, ch14Cotangent_split]


section ManifoldChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

open Filter Topology in
/-- The literal chart derivative of a scalar function compares to its
actual manifold derivative on the chosen chart, at its centre. -/
theorem mfderiv_eq_chartCovector (f : M → ℂ) (p : M)
    (hreal : DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p))
    (u : TangentSpace 𝓘(ℝ, C) p) :
    mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℂ) f p u =
      fderiv ℝ (f ∘ (chartAt C p).symm) (chartAt C p p)
        (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p u) := by
  let e := chartAt C p
  let g := f ∘ e.symm
  have hs : p ∈ e.source := mem_chart_source C p
  have he : e.MDifferentiable 𝓘(ℝ, C) 𝓘(ℝ, C) := mdifferentiable_chart p
  have hdiff : MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, ℂ) g (e p) :=
    hreal.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have heq : (g ∘ e) =ᶠ[𝓝 p] f := by
    filter_upwards [e.open_source.mem_nhds hs] with q hq
    exact congrArg f (e.left_inv hq)
  have hmap :=
    mfderiv_comp_apply p hdiff (he.mdifferentiableAt hs) u
  rw [heq.mfderiv_eq] at hmap
  rw [mfderiv_eq_fderiv] at hmap
  exact hmap

/-- One-form statement of b007 at a point of the manifold, using the
actual atlas exterior derivative of the actual scalar zero-form. -/
theorem atlasWirtingerExteriorDerivative (f : M → ℂ) (p : M)
    (u : TangentSpace 𝓘(ℝ, C) p) :
    let e := chartAt C p
    let b := f ∘ e.symm
    let w := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p u
    (ComplexForm.exteriorDerivative (complexFunctionZeroForm f)) p ![u] =
      (∑ j, dzCoordinate b (e p) j * dz j w) +
      ∑ j, dConjugateZCoordinate b (e p) j * dzbar j w := by
  dsimp only
  rw [exteriorDerivative_complexFunctionZeroForm_apply]
  have h := coordinateWirtingerDerivative (f ∘ (chartAt C p).symm) (chartAt C p p)
  rw [h]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]

/-- Block b009 for the original manifold operators: on a chart whose
derivative intertwines J with multiplication by i, both coefficient
sums pull back to the original `del` and `delBar`. -/
theorem atlasWirtingerProjections (J : AlmostComplexStructure C M)
    (f : M → ℂ) (p : M)
    (hreal : DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p))
    (hJ : ∀ u : TangentSpace 𝓘(ℝ, C) p,
      let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p
      de (J.endomorphism p u) = Complex.I • de u)
    (u : TangentSpace 𝓘(ℝ, C) p) :
    let e := chartAt C p
    let b := f ∘ e.symm
    let w := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p u
    del J f p u = (∑ j, dzCoordinate b (e p) j * dz j w) ∧
    delBar J f p u = (∑ j, dConjugateZCoordinate b (e p) j * dzbar j w) := by
  dsimp only
  let e := chartAt C p
  let b := f ∘ e.symm
  let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p
  let w : C := de u
  let L := fderiv ℝ b (e p)
  let df : C →L[ℝ] ℂ := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℂ) f p
  have hdu : df u = L w := mfderiv_eq_chartCovector f p hreal u
  have hdJu : df (J.endomorphism p u) = L (mulI w) := by
    have hh : df (J.endomorphism p u) = L (de (J.endomorphism p u)) :=
      mfderiv_eq_chartCovector f p hreal (J.endomorphism p u)
    have hJu : de (J.endomorphism p u) = mulI w := hJ u
    exact hh.trans (congrArg (fun t : C => L t) hJu)
  obtain ⟨h₁, h₂⟩ := coordinateWirtingerProjections b (e p)
  constructor
  · change (df u - Complex.I * df (J.endomorphism p u))/2 = _
    rw [hdu, hdJu, ← ch14CotangentTen_apply mulI L w, h₁]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl
  · change (df u + Complex.I * df (J.endomorphism p u))/2 = _
    rw [hdu, hdJu, ← ch14CotangentZeroOne_apply mulI L w, h₂]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl

end ManifoldChart

end Ch15Wirtinger

#print axioms Ch15Wirtinger.dz_eq_dx_add_i_dy
#print axioms Ch15Wirtinger.dzbar_eq_dx_sub_i_dy
#print axioms Ch15Wirtinger.realCovectorExpansion
#print axioms Ch15Wirtinger.projectedCovectorExpansions
#print axioms Ch15Wirtinger.coordinateWirtingerProjections
#print axioms Ch15Wirtinger.coordinateWirtingerDerivative

#print axioms Ch15Wirtinger.mfderiv_eq_chartCovector
#print axioms Ch15Wirtinger.atlasWirtingerExteriorDerivative
#print axioms Ch15Wirtinger.atlasWirtingerProjections

end CannasHarness.Smooth

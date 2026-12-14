import CannasHarness.HW23ActualModelExteriorLeibniz

/-! The genuine exterior derivative is a graded derivation in any
finite-dimensional real model chart, in all pure exterior degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J K : Type*} [Fintype J] [Fintype K]

def scalarWedgeSeries (f : J → E → ℝ) (a : J → EA (Module.Dual ℝ E)) (u : E) :
    EA (Module.Dual ℝ E) :=
  ∑ i, f i u • a i

def diffScalarWedgeSeries (f : J → E → ℝ) (a : J → EA (Module.Dual ℝ E)) (u : E) :
    EA (Module.Dual ℝ E) :=
  ∑ i, ι ℝ (fderiv ℝ (f i) u).toLinearMap * a i

theorem scalarWedgeSeries_mul (f : J → E → ℝ) (g : K → E → ℝ)
    (a : J → EA (Module.Dual ℝ E)) (b : K → EA (Module.Dual ℝ E)) :
    (fun u => scalarWedgeSeries f a u * scalarWedgeSeries g b u) =
      scalarWedgeSeries (fun (i : J × K) u => f i.1 u * g i.2 u) (fun i => a i.1 * b i.2) := by
  funext u
  unfold scalarWedgeSeries
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_smul_comm]

theorem diffScalarWedgeSeries_mul (n : ℕ) (f : J → E → ℝ) (g : K → E → ℝ)
    (a : J → EA (Module.Dual ℝ E)) (b : K → EA (Module.Dual ℝ E)) (q : E)
    (hf : ∀ i, DifferentiableAt ℝ (f i) q) (hg : ∀ j, DifferentiableAt ℝ (g j) q)
    (ha : ∀ i, a i ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    diffScalarWedgeSeries (fun (i : J × K) u => f i.1 u * g i.2 u) (fun i => a i.1 * b i.2) q =
      diffScalarWedgeSeries f a q * scalarWedgeSeries g b q +
      (-1:ℝ)^n • (scalarWedgeSeries f a q * diffScalarWedgeSeries g b q) := by
  classical
  unfold diffScalarWedgeSeries scalarWedgeSeries
  rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    chartExteriorD_monomialProduct n (f i) (g j) q (hf i) (hg j) (ha i) (b j)))

variable [FiniteDimensional ℝ E]

theorem chartExteriorD_scalarWedgeSeries (n : ℕ)
    (f : J → E → ℝ) (a : J → EA (Module.Dual ℝ E)) (q : E)
    (hf : ∀ i, DifferentiableAt ℝ (f i) q)
    (ha : ∀ i, a i ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    chartExteriorD n (scalarWedgeSeries f a) q = diffScalarWedgeSeries f a q :=
  chartExteriorD_weightedSum n f a q hf ha

theorem chartExteriorD_super_series (n m : ℕ) (f : J → E → ℝ) (g : K → E → ℝ)
    (a : J → EA (Module.Dual ℝ E)) (b : K → EA (Module.Dual ℝ E)) (q : E)
    (hf : ∀ i, DifferentiableAt ℝ (f i) q) (hg : ∀ j, DifferentiableAt ℝ (g j) q)
    (ha : ∀ i, a i ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) (hb : ∀ j, b j ∈ ⋀[ℝ]^m (Module.Dual ℝ E)) :
    chartExteriorD (n+m) (fun u => scalarWedgeSeries f a u * scalarWedgeSeries g b u) q =
      chartExteriorD n (scalarWedgeSeries f a) q * scalarWedgeSeries g b q +
      (-1:ℝ)^n • (scalarWedgeSeries f a q * chartExteriorD m (scalarWedgeSeries g b) q) := by
  rw [scalarWedgeSeries_mul,chartExteriorD_scalarWedgeSeries n f a q hf ha,
    chartExteriorD_scalarWedgeSeries m g b q hg hb]
  have hf' (i : J × K) : DifferentiableAt ℝ (fun u => f i.1 u * g i.2 u) q :=
    (hf i.1).mul (hg i.2)
  have ha' (i : J × K) : a i.1 * b i.2 ∈ ⋀[ℝ]^(n+m) (Module.Dual ℝ E) :=
    fibre_wedge (ha i.1) (hb i.2)
  rw [chartExteriorD_scalarWedgeSeries (n+m) _ _ q hf' ha']
  exact diffScalarWedgeSeries_mul n f g a b q hf hg ha

def actualModelExteriorCoefficient (n : ℕ) (a : E → EA (Module.Dual ℝ E))
    (i : exteriorIndices E n) (q : E) : ℝ :=
  exteriorTupleContinuous n (a q) (nativeBasisTuple n i)

theorem actualModelExteriorCoefficient_differentiable (n : ℕ) (a : E → EA (Module.Dual ℝ E)) (q : E)
    (h : DifferentiableAt ℝ (fun u => exteriorTupleContinuous n (a u)) q) (i : exteriorIndices E n) :
    DifferentiableAt ℝ (actualModelExteriorCoefficient n a i) q :=
  (ContinuousAlternatingMap.apply ℝ E ℝ (nativeBasisTuple n i)).differentiableAt.comp q h

theorem actualModelExterior_expansion (n : ℕ) (a : E → EA (Module.Dual ℝ E))
    (ha : ∀ u, a u ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    scalarWedgeSeries (actualModelExteriorCoefficient n a) (nativeBasisWedge n) = a :=
  funext (fun u => realizeAlternatingExterior_evaluate n (ha u))

theorem chartExteriorD_super (n m : ℕ) (a b : E → EA (Module.Dual ℝ E)) (q : E)
    (ha : ∀ u, a u ∈ ⋀[ℝ]^n (Module.Dual ℝ E))
    (hb : ∀ u, b u ∈ ⋀[ℝ]^m (Module.Dual ℝ E))
    (hA : DifferentiableAt ℝ (fun u => exteriorTupleContinuous n (a u)) q)
    (hB : DifferentiableAt ℝ (fun u => exteriorTupleContinuous m (b u)) q) :
    chartExteriorD (n+m) (fun u => a u * b u) q =
      chartExteriorD n a q * b q + (-1:ℝ)^n • (a q * chartExteriorD m b q) := by
  have eq := chartExteriorD_super_series n m (actualModelExteriorCoefficient n a)
    (actualModelExteriorCoefficient m b) (nativeBasisWedge n) (nativeBasisWedge m) q
    (actualModelExteriorCoefficient_differentiable n a q hA)
    (actualModelExteriorCoefficient_differentiable m b q hB)
    (nativeBasisWedge_degree n) (nativeBasisWedge_degree m)
  simpa only [actualModelExterior_expansion n a ha,actualModelExterior_expansion m b hb] using eq

#print axioms scalarWedgeSeries_mul
#print axioms diffScalarWedgeSeries_mul
#print axioms chartExteriorD_scalarWedgeSeries
#print axioms chartExteriorD_super_series
#print axioms actualModelExteriorCoefficient_differentiable
#print axioms actualModelExterior_expansion
#print axioms chartExteriorD_super

end CannasHarness.HW23

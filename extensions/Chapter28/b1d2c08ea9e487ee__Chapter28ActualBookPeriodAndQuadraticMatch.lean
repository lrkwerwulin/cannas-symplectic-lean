import CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Topology BigOperators
namespace CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor

section Period
variable {N I K : Type} [Fintype N] [Fintype I]

/-- The true simultaneous primitive period vector is the sum of the
literal marked integer columns in the same ambient coordinates. -/
def actualBookMarkedDiagonalPeriod (normal:I→N→ℤ) (n:N) : ℝ :=
  ∑i:I,(normal i n:ℝ)

/-- The literal integer torus map sends simultaneous period-one
rotation to the periodization of the sum of the signed columns. -/
theorem actualIntegerBookDiagonalPeriod_eq (normal:I→N→ℤ) (r:ℝ) :
    integerTorusHom (fun n i↦normal i n) (fun _ :I↦Circle.exp (2*Real.pi*r))=
      actualTorusPeriodization (r•actualBookMarkedDiagonalPeriod normal) := by
  let T : ℝ := 2*Real.pi*r
  funext n
  have hProd (s:Finset I) :
      (∏i∈s,(Circle.exp T)^(normal i n))=
        Circle.exp (∑i∈s,((normal i n:ℤ):ℝ)*T) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,Circle.exp_add,
        Circle.exp_intCast_mul T (normal i n)]
  change (∏i:I,(Circle.exp T)^(normal i n))=
    Circle.exp (2*Real.pi*(r*actualBookMarkedDiagonalPeriod normal n))
  rw [hProd Finset.univ]
  congr 1
  change (∑i:I,(normal i n:ℝ)*(2*Real.pi*r))=
    2*Real.pi*(r*∑i:I,(normal i n:ℝ))
  rw [←Finset.sum_mul]
  ring

/-- No chosen native diagonal calibration is needed in addition
to the actual marked book monomial homomorphism. The literal group
images agree on the complete simultaneous real period path. -/
theorem actualBookMarkedDiagonalPeriod_eq
    (H:Subgroup (N→Circle)) (χ:H≃*(K→Circle)) (e:I≃K) (normal:I→N→ℤ)
    (hExact : ∀a:I→Circle,(χ.symm (fun k↦a (e.symm k))).val=
      integerTorusHom (fun n i↦normal i n) a) :
    ∀r:ℝ,(χ.symm (fun _ :K↦Circle.exp (2*Real.pi*r))).val=
      actualTorusPeriodization (r•actualBookMarkedDiagonalPeriod normal) := by
  intro r
  exact (hExact (fun _ :I↦Circle.exp (2*Real.pi*r))).trans
    (actualIntegerBookDiagonalPeriod_eq normal r)
end Period

section Quadratic
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Polarization needs equality of actual diagonal moment
readouts only near zero. Quadratic scaling extends that local
equality to every slice direction before taking the symmetric
part, with no unjustified extrapolation of nonhomogeneous data. -/
theorem actualQuadraticSymmetricPair_eq_of_localDiagonal
    (U:Set S) (hU:IsOpen U) (h0:(0:S)∈U)
    (A B:S→L[ℝ]S→L[ℝ]ℝ)
    (hDiag:∀w∈U,A w w=B w w) :
    actualQuadraticSymmetricPair A=actualQuadraticSymmetricPair B := by
  have hd (w:S) : A w w=B w w := by
    let ray : ℝ→S := fun t↦t•w
    have hRay : Continuous ray := continuous_id.smul continuous_const
    have hR0 : ray 0=0 := zero_smul _ _
    have hn : ∀ᶠ t in 𝓝[>] (0:ℝ),ray t∈U :=
      ((hRay.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (hR0.symm ▸ hU.mem_nhds h0)
    obtain ⟨t,ht,hPos⟩ := (hn.and self_mem_nhdsWithin).exists
    have hp : t*(t*A w w)=t*(t*B w w) := calc
      _=A (ray t) (ray t) := by simp [ray,smul_eq_mul]
      _=B (ray t) (ray t) := hDiag (ray t) ht
      _=_ := by simp [ray,smul_eq_mul]
    exact mul_left_cancel₀ (ne_of_gt hPos) (mul_left_cancel₀ (ne_of_gt hPos) hp)
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change A u v+A v u=B u v+B v u
  have h := hd (u+v)
  have h' : A u u+A v u+(A u v+A v v)=B u u+B v u+(B u v+B v v) := by
    simpa only [map_add,add_apply] using h
  linarith [hd u,hd v]
end Quadratic

end CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch

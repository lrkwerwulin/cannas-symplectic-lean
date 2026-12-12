import CannasHarness.Chapter30ActualPfaffianBasisCongruence
import CannasHarness.Chapter30ActualLiteralLiouvilleSupport

/-! Literal coordinate formula of Cannas Definition 30.1. On the
original chart target, the named Liouville density is the absolute
evaluation of the actual normalized top exterior power; on ordered
symplectic pairs the signed normalization is +1. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Module Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualTopWedge
open Ch30LiteralLiouville

section TwoSlots
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
omit [Module ℝ V] in
private theorem replace_first (z x : V) :
    Function.update (![0,z] : Fin 2→V) (0:Fin 2) x = ![x,z] := by
  funext i
  fin_cases i <;> simp [Function.update]

omit [Module ℝ V] in
private theorem replace_second (x z : V) :
    Function.update (![x,0] : Fin 2→V) (1:Fin 2) z = ![x,z] := by
  funext i
  fin_cases i <;> simp [Function.update]

def actualAlternatingTwoBilin (a : V [⋀^Fin 2]→ₗ[ℝ]ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂' ℝ ℝ (fun u v => a ![u,v])
    (fun x y z => by
      simpa only [replace_first,AlternatingMap.coe_multilinearMap] using a.toMultilinearMap.map_update_add ![0,z] 0 x y)
    (fun c x z => by
      simpa only [replace_first,AlternatingMap.coe_multilinearMap] using a.toMultilinearMap.map_update_smul ![0,z] 0 c x)
    (fun x y z => by
      simpa only [replace_second,AlternatingMap.coe_multilinearMap] using a.toMultilinearMap.map_update_add ![x,0] 1 y z)
    (fun c x z => by
      simpa only [replace_second,AlternatingMap.coe_multilinearMap] using a.toMultilinearMap.map_update_smul ![x,0] 1 c z)

@[simp] theorem actual_alternating_two_bilin_apply (a : V [⋀^Fin 2]→ₗ[ℝ]ℝ) (u v : V) :
    actualAlternatingTwoBilin a u v = a ![u,v] := rfl

theorem actual_alternating_two_bilin_isAlt (a : V [⋀^Fin 2]→ₗ[ℝ]ℝ) :
    (actualAlternatingTwoBilin a).IsAlt := by
  intro u
  change a ![u,u]=0
  exact a.map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by decide)
end TwoSlots

/-- The adjacent order of pairs in the literal standard chart tuple,
with false/true selecting the first/second vector of each pair. -/
def actualPairedChartOrder (n : ℕ) : (Fin n×Bool) ≃ Fin (2*n) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)

def actualChartNormalizedTopExterior (order : (Fin n×Bool) ≃ Fin (2*n))
    (w : SymplecticForm ES M) (p : M) (y : ES) : ES [⋀^Fin (2*n)]→ₗ[ℝ]ℝ :=
  (actualNormalizedPairedTopWedge
    (actualAlternatingTwoBilin (Form.inChart w.form p y).toAlternatingMap)).domDomCongr order

/-- The original density definition has no unchecked Pfaffian
replacement left in the comparison. The proof permits every order,
and the absolute value is necessary in an unoriented chart. -/
theorem actual_original_liouvilleDensity_eq_abs_chart_normalized_top_exterior
    (order : (Fin n×Bool) ≃ Fin (2*n))
    (w : SymplecticForm ES M) (p : M) (y : ES) (hy : y∈(chartAt ES p).target) :
    liouvilleDensity w p y =
      |actualChartNormalizedTopExterior order w p y (fun i => EuclideanSpace.single i 1)| := by
  let a := Form.inChart w.form p y
  let B := actualAlternatingTwoBilin a.toAlternatingMap
  let v : (Fin n×Bool)→ES := fun i => EuclideanSpace.single (order i) 1
  let D : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
    a ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have hDim : Module.finrank ℝ ES=2*n := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis)
  have hND (u : ES) (h : ∀ t : ES, B u t=0) : u=0 :=
    actual_original_symplectic_coordinate_alternating_nonDegenerate w p y hy u h
  have hA : actualPairingMatrix B v=D.submatrix order order := rfl
  have hS := actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge
    n hDim B (actual_alternating_two_bilin_isAlt a.toAlternatingMap) hND v
  rw [hA,Matrix.det_submatrix_equiv_self] at hS
  exact hS

/-- The actual top tensor is nonzero on every chart target and has
positive coefficient on a genuine ordered symplectic basis. This
is a pointwise orientation assertion, not a new global atlas. -/
theorem actual_original_chart_top_exterior_positive_in_symplectic_basis
    (w : SymplecticForm ES M) (p : M) (y : ES) (hy : y∈(chartAt ES p).target) :
    ∃ b : Basis (Fin n×Bool) ℝ ES,
      (∀ i j, Form.inChart w.form p y ![b i,b j]=canonicalPairedSkew (Fin n) i j) ∧
      actualNormalizedPairedTopWedge
        (actualAlternatingTwoBilin (Form.inChart w.form p y).toAlternatingMap) b=1 := by
  let a := Form.inChart w.form p y
  let B := actualAlternatingTwoBilin a.toAlternatingMap
  have hDim : Module.finrank ℝ ES=2*n := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis)
  have hND (u : ES) (h : ∀ v : ES, B u v=0) : u=0 :=
    actual_original_symplectic_coordinate_alternating_nonDegenerate w p y hy u h
  obtain ⟨b,hb⟩ := actual_nondegenerate_paired_darboux_basis n B
    (actual_alternating_two_bilin_isAlt a.toAlternatingMap) hND hDim
  exact ⟨b,hb,actual_normalized_top_wedge_canonical_evaluation B b hb⟩

variable [MeasurableSpace M]

theorem actual_original_liouville_chart_integral_of_normalized_top_exterior
    (order : (Fin n×Bool) ≃ Fin (2*n)) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (p : M) (A : Set ES) (hA : MeasurableSet A) (hSub : A⊆(chartAt ES p).target) :
    η.measure ((chartAt ES p).symm '' A) =
      ∫⁻ y in A, ENNReal.ofReal
        |actualChartNormalizedTopExterior order w p y (fun i => EuclideanSpace.single i 1)| ∂volume := by
  rw [η.local_density p A hA hSub]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hA] with y hy
  rw [actual_original_liouvilleDensity_eq_abs_chart_normalized_top_exterior order w p y (hSub hy)]

#print axioms actual_alternating_two_bilin_isAlt
#print axioms actual_original_liouvilleDensity_eq_abs_chart_normalized_top_exterior
#print axioms actual_original_chart_top_exterior_positive_in_symplectic_basis
#print axioms actual_original_liouville_chart_integral_of_normalized_top_exterior
end CannasHarness.Smooth.Ch30ActualTopWedge

import CannasHarness.Chapter11HoferNativeBishopOriginalRoundOutwardFlux

/-! The actual radius, distance and measure here are Euclidean
Cartesian quantities. The boundary Poisson weight includes its
arc-length normalization, with the sign for an outward height flux.
This module proves its local lower comparison, not a representation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn

def nativeHoferEuclideanRadius (y : P) : ℝ := ‖Complex.equivRealProdCLM.symm y‖

theorem native_hofer_euclidean_radius_continuous : Continuous nativeHoferEuclideanRadius :=
  Complex.equivRealProdCLM.symm.continuous.norm

theorem native_hofer_native_radius_sq_eq_euclidean (y : P) :
    nativeHoferRadiusSq y=(nativeHoferEuclideanRadius y)^2 :=
  native_round_radius_sq_of_prod y

/-- Actual normal kernel, normalized with respect to boundary arc
length, evaluated on the original round disk. -/
def nativeHoferRoundBoundaryPoissonWeight (r : ℝ) (p y : P) : ℝ :=
  (r^2-nativeHoferRadiusSq y)/(k*r*nativeHoferRadiusSq (y-p))

/-- The two quantitative conditions concern the same original seam
point p. The depth is r-|y|, not a product norm or another seam. -/
def nativeHoferRoundSeamConcentrationBlock (r ρ c C : ℝ) (p : P) : Set P :=
  nativeHoferRoundDisk r ∩
    {y|nativeHoferEuclideanRadius (y-p)≤C*ρ ∧ c*ρ≤r-nativeHoferEuclideanRadius y}

theorem native_hofer_round_seam_concentration_block_measurable (r ρ c C : ℝ) (p : P) :
    MeasurableSet (nativeHoferRoundSeamConcentrationBlock r ρ c C p) := by
  apply (native_hofer_round_disk_isOpen r).measurableSet.inter
  exact (isClosed_le (native_hofer_euclidean_radius_continuous.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet.inter
    (isClosed_le continuous_const
      (continuous_const.sub native_hofer_euclidean_radius_continuous)).measurableSet

theorem native_hofer_round_boundary_poisson_weight_positive {r : ℝ} (hr : 0<r)
    {p y : P} (hp : p∈nativeRoundBoundary r) (hy : y∈nativeHoferRoundDisk r) :
    0<nativeHoferRoundBoundaryPoissonWeight r p y := by
  have hY : nativeHoferRadiusSq y<r^2 := hy
  have hP : nativeHoferRadiusSq p=r^2 := hp
  have hYP : y-p≠0 := sub_ne_zero.mpr (by rintro rfl; exact hY.ne hP)
  have hD : 0<nativeHoferRadiusSq (y-p) := by
    rw [native_hofer_native_radius_sq_eq_euclidean]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h=>hYP (Complex.equivRealProdCLM.symm.injective
      (h.trans (map_zero _).symm))))
  exact div_pos (sub_pos.mpr hY) (mul_pos (mul_pos native_hofer_turn_pos hr) hD)

theorem native_hofer_round_boundary_poisson_weight_inverse_scale
    {r ρ c C : ℝ} (hr : 0<r) (hρ : 0<ρ) (hc : 0<c) (hC : 0<C) {p y : P}
    (hp : p∈nativeRoundBoundary r) (hy : y∈nativeHoferRoundSeamConcentrationBlock r ρ c C p) :
    (c/(k*C^2))/ρ≤nativeHoferRoundBoundaryPoissonWeight r p y := by
  let d := nativeHoferEuclideanRadius (y-p)
  let s := nativeHoferEuclideanRadius y
  have hAt : nativeHoferRadiusSq p=r^2 := hp
  have hIn : nativeHoferRadiusSq y<r^2 := hy.1
  have hNear : d≤C*ρ := hy.2.1
  have hDeep : c*ρ≤r-s := hy.2.2
  have hY : y-p≠0 := sub_ne_zero.mpr (by rintro rfl; exact hIn.ne hAt)
  have hd : 0<d := norm_pos_iff.mpr (fun h=>hY (Complex.equivRealProdCLM.symm.injective
    (h.trans (map_zero _).symm)))
  have hs : 0≤s := norm_nonneg _
  have hDen : 0<k*r*d^2 := mul_pos (mul_pos native_hofer_turn_pos hr) (sq_pos_of_pos hd)
  have hDenLe : k*r*d^2≤k*r*(C*ρ)^2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ hd.le (mul_pos hC hρ).le).mpr hNear)
      (mul_pos native_hofer_turn_pos hr).le
  have hNum : r*(c*ρ)≤r^2-s^2 := calc
    _≤r*(r-s) := mul_le_mul_of_nonneg_left hDeep hr.le
    _≤(r+s)*(r-s) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs)
      ((mul_pos hc hρ).le.trans hDeep)
    _=_ := by ring
  have hQ : 0<(c/(k*C^2))/ρ :=
    div_pos (div_pos hc (mul_pos native_hofer_turn_pos (sq_pos_of_pos hC))) hρ
  unfold nativeHoferRoundBoundaryPoissonWeight
  rw [native_hofer_native_radius_sq_eq_euclidean,native_hofer_native_radius_sq_eq_euclidean]
  change (c/(k*C^2))/ρ≤(r^2-s^2)/(k*r*d^2)
  apply (le_div_iff₀ hDen).mpr
  calc
    _≤(c/(k*C^2))/ρ*(k*r*(C*ρ)^2) := mul_le_mul_of_nonneg_left hDenLe hQ.le
    _=r*(c*ρ) := by field_simp [native_hofer_turn_pos.ne',hC.ne',hρ.ne']
    _≤_ := hNum

theorem native_hofer_round_boundary_weighted_integral_lower_from_block_mass
    {r ρ c C ε : ℝ} (hr : 0<r) (hρ : 0<ρ) (hc : 0<c) (hC : 0<C) {p : P}
    (hp : p∈nativeRoundBoundary r) (f : P→ℝ)
    (hF : IntegrableOn f (nativeHoferRoundDisk r) volume)
    (hWF : IntegrableOn (fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*f y)
      (nativeHoferRoundDisk r) volume)
    (hPos : ∀ y∈nativeHoferRoundDisk r,0≤f y)
    (hMass : ε≤∫ y in nativeHoferRoundSeamConcentrationBlock r ρ c C p,f y ∂volume) :
    ((c*ε)/(k*C^2))/ρ ≤
      ∫ y in nativeHoferRoundDisk r,nativeHoferRoundBoundaryPoissonWeight r p y*f y ∂volume := by
  let D := nativeHoferRoundDisk r
  let S := nativeHoferRoundSeamConcentrationBlock r ρ c C p
  let q := (c/(k*C^2))/ρ
  let g := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*f y
  have hS : S⊆D := inter_subset_left
  have hm : MeasurableSet S := native_hofer_round_seam_concentration_block_measurable _ _ _ _ _
  have hq : 0≤q := (div_pos (div_pos hc (mul_pos native_hofer_turn_pos (sq_pos_of_pos hC))) hρ).le
  have hNN : 0≤ᵐ[(volume:Measure P).restrict D] g :=
    (ae_restrict_iff' (native_hofer_round_disk_isOpen r).measurableSet).mpr
      (Eventually.of_forall (fun y hy=>
        mul_nonneg (native_hofer_round_boundary_poisson_weight_positive hr hp hy).le (hPos y hy)))
  calc
    _=q*ε := by dsimp [q]; ring
    _≤q*(∫ y in S,f y ∂volume) := mul_le_mul_of_nonneg_left hMass hq
    _=(∫ y in S,q*f y ∂volume) := (integral_const_mul q f).symm
    _≤∫ y in S,g y ∂volume :=
      setIntegral_mono_on ((hF.mono_set hS).const_mul q) (hWF.mono_set hS) hm
        (fun y hy=>mul_le_mul_of_nonneg_right
          (native_hofer_round_boundary_poisson_weight_inverse_scale hr hρ hc hC hp hy)
          (hPos y (hS hy)))
    _≤_ := setIntegral_mono_set hWF hNN (Eventually.of_forall hS)

#print axioms native_hofer_round_seam_concentration_block_measurable
#print axioms native_hofer_round_boundary_poisson_weight_positive
#print axioms native_hofer_round_boundary_poisson_weight_inverse_scale
#print axioms native_hofer_round_boundary_weighted_integral_lower_from_block_mass
end CannasHarness.Smooth.Ch11HoferNativeBoundary

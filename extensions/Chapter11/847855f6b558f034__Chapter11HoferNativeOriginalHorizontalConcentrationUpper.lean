import CannasHarness.Chapter11HoferNativeBishopSameLimitHorizontalSeamAction
import CannasHarness.Chapter11HoferNativeSourceAtomForcesOriginalHorizontalArea

/-! The converse to the existing original boundary-atom lower bound.
First freeze a genuine radial exterior pole (so only a fixed continuous
test is used in the original weak limit). Its integral against the limit
circle law can be made arbitrarily close to the true atom by dominated
convergence of the exterior peaks. Continuity then bounds the original
horizontal mass of a sufficiently small fixed source neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

theorem native_hofer_original_exterior_peak_integrals_tend_to_actual_circle_singleton
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν (nativeRoundBoundary r)ᶜ=0) :
    Tendsto (fun j=>∫ x,nativeHoferExteriorClosedDiskPeak r (nativeHoferExteriorRadialPole p j) x ∂ν)
      atTop (𝓝 (ν.real {p})) := by
  let Z := nativeHoferExteriorRadialPole p
  let d := fun j=>nativeHoferExteriorClosedDiskPeak r (Z j)
  let g := ({p}:Set P).indicator (fun _ : P=>(1:ℝ))
  have hData (j : ℕ) :=
    native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr
      (native_hofer_exterior_radial_pole_is_strictly_outside hr hp j)
  have hMeas (j : ℕ) : AEStronglyMeasurable (d j) ν := (hData j).1.aestronglyMeasurable
  have hBound (j : ℕ) : ∀ᵐ x ∂ν,‖d j x‖≤(1:ℝ) :=
    Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg ((hData j).2.1 x).1]; exact ((hData j).2.1 x).2)
  have hS : ∀ᵐ x ∂ν,x∈nativeRoundBoundary r := ae_iff.mpr hSupp
  have hP (x : P) (hx : x∈nativeRoundBoundary r) :
      Tendsto (fun j=>d j x) atTop (𝓝 (g x)) := by
    by_cases hxp : x=p
    · subst x
      have hD (j : ℕ) : d j p=1 := native_hofer_exterior_radial_peak_is_one_at_boundary_point hr hp j
      have hG : g p=1 := by simp [g]
      simpa only [hD,hG] using (tendsto_const_nhds (x:=(1:ℝ)))
    · have hxD : x∈nativeHoferRoundClosedDisk r := (show nativeHoferRadiusSq x=r^2 from hx).le
      rw [show g x=0 from indicator_of_notMem (show x∉({p}:Set P) from hxp) _]
      refine tendsto_order.mpr ⟨?_,?_⟩
      · intro l hl
        exact Eventually.of_forall (fun j=>hl.trans_le ((hData j).2.1 x).1)
      · intro u hu
        have hδ : 0<dist x p := dist_pos.mpr hxp
        exact (native_hofer_exterior_radial_peak_uniform_off_point_on_closed_disk hr hp hδ (half_pos hu)).mono
          (fun j hj=>(hj x hxD le_rfl).trans_lt (half_lt_self hu))
  have hInt : (∫ x,g x ∂ν)=ν.real {p} := by
    change (∫ x,({p}:Set P).indicator (fun _ : P=>(1:ℝ)) x ∂ν)=_
    rw [integral_indicator (measurableSet_singleton p),setIntegral_const,smul_eq_mul,mul_one]
  have h := tendsto_integral_of_dominated_convergence (fun _ : P=>(1:ℝ)) hMeas
    (integrable_const _) hBound (hS.mono fun x hx=>hP x hx)
  rwa [hInt] at h

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_horizontal_small_neighborhood_under_any_upper_atom_threshold
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν (nativeRoundBoundary r)ᶜ=0)
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n))
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (p : P) (hp : p∈nativeRoundBoundary r) (q : ℝ) (hq : ν.real {p}<q) :
    ∃ δ>0,∀ᶠ n in atTop,
      (∫ x in ball p δ∩nativeHoferRoundDisk r,
         nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n)) x)<q := by
  let A := ν.real {p}
  let M₀ := (A+q)/2
  let κ := M₀/q
  let D := nativeHoferRoundDisk r
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n)) (e n)
  let H := fun n=>nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n))
  let Λ := fun n=>nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection (m n)) r
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hq₀ : 0<q := hA.trans_lt hq
  have hAM : A<M₀ := by dsimp only [M₀]; linarith
  have hMq : M₀<q := by dsimp only [M₀]; linarith
  have hκ : 0<κ := div_pos (hA.trans_lt hAM) hq₀
  have hκOne : κ<1 := (div_lt_iff₀ hq₀).mpr (by simpa only [one_mul] using hMq)
  obtain ⟨j,hj⟩ :=
    ((native_hofer_original_exterior_peak_integrals_tend_to_actual_circle_singleton hr hp ν hSupp).eventually
      (Iio_mem_nhds hAM)).exists
  let z := nativeHoferExteriorRadialPole p j
  let v := nativeHoferExteriorClosedDiskPeak r z
  let w := fun x=>nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z x
  let W := nativeHoferExteriorPoleDomain z
  have hz : r<‖z‖ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp j
  obtain ⟨hv,hUnit,hEq⟩ := native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz
  have hV : v p=1 := native_hofer_exterior_radial_peak_is_one_at_boundary_point hr hp j
  have hAt : κ<v p := by rw [hV]; exact hκOne
  have hWV : v ⁻¹' Ioi κ∈𝓝 p :=
    hv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hAt)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hWV
  let U := ball p δ
  have hU : MeasurableSet U := measurableSet_ball
  have hOpen : IsOpen W := native_hofer_exterior_pole_domain_open z
  have hDW : nativeHoferRoundClosedDisk r⊆W := native_hofer_exterior_pole_avoids_closed_disk hr hz
  have hS := native_hofer_exterior_disk_test_smooth z
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_const.mul hS
  have hLap (x : P) (hx : x∈D) : nativeCylinderLaplacian w x=0 := by
    let g := nativeHoferExteriorDiskTest z
    have hE : w=fun y=>nativeHoferExteriorPeakCoefficient r z*g y+(0:ℝ)*g y+0 := by
      funext y
      simp [w,g]
    have hxW := hDW (native_hofer_round_disk_subset_closed r hx)
    rw [hE,native_hofer_actual_laplacian_linear g g _ _ _ hOpen hS hS x hxW,
      native_hofer_exterior_disk_test_true_laplacian_zero z x hxW]
    simp
  have hPair (n : ℕ) : (∫ x,v x ∂(Λ n))=∫ x,v x ∂(μ n) :=
    actual_native_bishop_original_harmonic_test_integrals_equal F hr hα hX hJJ hPos
      (m n) (b n) (hρ n) v w hv hEq hOpen hDW hw hLap
  have hLim : Tendsto (fun n=>∫ x,v x ∂(μ n)) atTop (𝓝 (∫ x,v x ∂ν)) :=
    hWeak v hv (fun x=>(hUnit x).1) (fun x=>(hUnit x).2)
  have hI : (∫ x,v x ∂ν)<M₀ := hj
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hLim.eventually (Iio_mem_nhds hI)] with n hn
  letI : IsFiniteMeasure (Λ n) :=
    (actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
      F hr hα hX hPos hO hι hK hKO (m n)).2.1
  have hIn : Integrable v (Λ n) := (integrable_const (1:ℝ)).mono' hv.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hUnit x).1]; exact (hUnit x).2))
  have hLow : κ*(Λ n).real U≤∫ x,v x ∂(Λ n) :=
    (setIntegral_ge_of_const_le_real hU (measure_ne_top (Λ n) U)
      (fun x hx=>(show κ<v x from hBall hx).le) hIn.integrableOn).trans
      (setIntegral_le_integral hIn (Eventually.of_forall (fun x=>(hUnit x).1)))
  have hLo : κ*(Λ n).real U<κ*q := by
    rw [show κ*q=M₀ from div_mul_cancel₀ _ hq₀.ne']
    exact hLow.trans_lt ((hPair n).symm ▸ hn)
  obtain ⟨hNon,hReal⟩ := actual_native_bishop_original_disk_horizontal_area_measure_subdomain
    F hr hα hX hPos (m n) U hU
  have hVal : (Λ n).real U=∫ x in U∩D,H n x := by
    rw [measureReal_def,show Λ n U=ENNReal.ofReal (∫ x in U∩D,H n x) from hReal,
      ENNReal.toReal_ofReal hNon]
  rw [hVal] at hLo
  exact lt_of_mul_lt_mul_left hLo hκ.le

#print axioms native_hofer_original_exterior_peak_integrals_tend_to_actual_circle_singleton
#print axioms actual_native_bishop_original_horizontal_small_neighborhood_under_any_upper_atom_threshold
end CannasHarness.Smooth.Ch11HoferNativeBubble


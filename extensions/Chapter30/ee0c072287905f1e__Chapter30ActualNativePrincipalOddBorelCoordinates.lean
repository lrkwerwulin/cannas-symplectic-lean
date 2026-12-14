import CannasHarness.Chapter30ActualNativePrincipalPhysicalChartMeasure
import CannasHarness.Chapter30ActualOriginalReferenceAffineOddTop
import CannasHarness.Chapter30ActualNativeOrientedChartIntegral

/-! The Borel measure on the original odd principal total space
has its actual signed top reference density in genuine one-period
phase/inverse-base-chart coordinates. No supplied coordinate mass
law or identity of the base and total spaces enters. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Filter Topology Module Manifold MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar Ch30ActualReferenceTopFrame
open Ch30ActualTopWedge Ch30NativeVolume Ch30LiteralLiouville
open scoped Ch30ActualPhaseHaar

variable {m : ℕ} {F P B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*m)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P]
local notation "EB" => RealCoordinates (2*m)
local notation "IB" => 𝓘(ℝ,EB)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IA" => (ModelWithCorners.prod IR IB)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

/-- The literal odd top coefficient in the actual physical phase
derivative and the true inverse chart derivative of the base. -/
def actualNativeOddPhysicalCoefficient (A : BookNativeStockCircleAtlas (E:=EB) (F:=F) π act) (α : Form F P 1) (Ω : Form EB B (2*m))
    (i : A.cover.Index) (g : Circle) (b : B) (y : EB) (t : ℝ) : ℝ := by
  let e := (chartAt EB b).symm
  let q := e y
  let φ : ℝ×B→P := bookNativePrincipalPhysicalParam (E:=EB) (F:=F) A i g
  let d : (ℝ×EB)→L[ℝ]F := mfderiv IA IP φ (t,q)
  let v : Fin (2*m)→EB := (show EB→L[ℝ]EB from mfderiv IB IB e y)∘actualLiouvilleOrderedBasis m
  exact actualNativePrincipalOddTop (E:=EB) (F:=F) π α Ω (φ (t,q))
    (Fin.cons (d (1,0)) (fun j=>d (0,v j)))


omit [IsManifold 𝓘(ℝ,EB) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P] in
theorem actual_native_odd_physical_coefficient_eq_base
    (A : BookNativeStockCircleAtlas (E:=EB) (F:=F) π act)
    (hInv : ∀ g z,π (act.action g z)=π z)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α)
    (Ω : Form EB B (2*m)) (i : A.cover.Index) (g : Circle) (b : B) (y : EB) (t : ℝ)
    (hy : (chartAt EB b).symm y∈(A.cover.opens i : Set B)) :
    actualNativeOddPhysicalCoefficient A α Ω i g b y t =
      Form.inChart Ω b y (actualLiouvilleOrderedBasis m) := by
  let e := (chartAt EB b).symm
  let q := e y
  let g' := actualBookCircleExp t*g
  let φ : ℝ×B→P := bookNativePrincipalPhysicalParam (E:=EB) (F:=F) A i g
  let d : (ℝ×EB)→L[ℝ]F := mfderiv IA IP φ (t,q)
  let v : Fin (2*m)→EB := (show EB→L[ℝ]EB from mfderiv IB IB e y)∘actualLiouvilleOrderedBasis m
  change actualNativePrincipalOddTop π α Ω (φ (t,q))
    (Fin.cons (d (1,0)) (fun j=>d (0,v j)))=Ω q v
  have hZ : φ (t,q)=bookNativeTranslatedSection A i g' q := by
    change act.action (actualBookCircleExp t) (act.action g (A.sec i q))=
      act.action (actualBookCircleExp t*g) (A.sec i q)
    exact (act.mul _ _ _).symm
  have hD := book_native_principal_physical_jet_at_time A i g t q hy
  rw [actual_native_principal_odd_top_eq_existing_tensor,hZ,
    show d=bookNativePrincipalPhysicalJet A i g' q from hD]
  exact book_native_principal_horizontal_top_tensor_coefficient A hInv i g' q hy α hN Ω v

omit [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P] in
theorem actual_native_odd_reference_signed_coefficient_eq_base
    (A : BookNativeStockCircleAtlas (E:=EB) (F:=F) π act)
    (hInv : ∀ g z,π (act.action g z)=π z)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α)
    (w : SymplecticForm EB B) (i : A.cover.Index) (g : Circle) (b : B) (y : EB) (t : ℝ)
    (hy : (chartAt EB b).symm y∈(A.cover.opens i : Set B)) (ht : y∈(chartAt EB b).target) :
    actualNativeOddPhysicalCoefficient A α (actualOriginalSmoothSymplecticVolume w) i g b y t =
      actualSignedLiouvilleInChart w b y := by
  rw [actual_native_odd_physical_coefficient_eq_base A hInv α hN _ i g b y t hy,
    actual_original_symplectic_volume_chart_exact w b y ht]
  change actualSignedLiouvilleInChart w b y *
    (actualLiouvilleOrderedBasis m).det (actualLiouvilleOrderedBasis m)=_
  rw [Basis.det_self,mul_one]

/-- An arbitrary Borel portion of a true base chart within a genuine
nonempty principal patch lifts, on its *whole* saturated inverse image,
to exactly the Borel measure computed by the literal physical phase
coordinates and actual odd reference density. -/
theorem actual_native_odd_reference_borel_coordinates
    (A : BookNativeStockCircleAtlas (E:=EB) (F:=F) π act)
    (hInv : ∀ g z,π (act.action g z)=π z)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α)
    (w : SymplecticForm EB B) (η : LiouvilleMeasure w)
    (i : A.cover.Index) (q₀ : A.cover.opens i) (g : Circle) (b : B) (s : ℝ)
    (U : Set EB) (hU : MeasurableSet U) (hT : U⊆(chartAt EB b).target)
    (hSub : ((chartAt EB b).symm '' U)⊆A.cover.opens i) :
    let W := (chartAt EB b).symm '' U
    let ρ := fun y : EB=>ENNReal.ofReal |actualNativeOddPhysicalCoefficient A α
      (actualOriginalSmoothSymplecticVolume w) i g b y s|
    let ν := (volume.restrict U).withDensity ρ
    ∃ x : EB→A.cover.opens i,Measurable x ∧
      (∀ y∈U,(x y).val=(chartAt EB b).symm y) ∧
      Measure.map (fun z : EB×ℝ=>actualNativePrincipalPatchClockMap (E:=EB) (F:=F) A i g (x z.1,z.2))
        (ν.prod (volume.restrict (Ioc s (s+1)))) =
        (actualNativePrincipalHaarLift (E:=EB) (F:=F) A η.measure).restrict (π ⁻¹' W) := by
  classical
  let c := chartAt EB b
  let W := c.symm '' U
  let ρ := fun y : EB=>ENNReal.ofReal |actualNativeOddPhysicalCoefficient A α
    (actualOriginalSmoothSymplecticVolume w) i g b y s|
  let ν := (volume.restrict U).withDensity ρ
  let a := fun y=>ENNReal.ofReal |actualSignedLiouvilleInChart w b y|
  let N := (volume.restrict U).withDensity a
  have hρ : ν=N := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure EB)) hU] with y hy
    rw [show ρ y=ENNReal.ofReal |actualNativeOddPhysicalCoefficient A α
      (actualOriginalSmoothSymplecticVolume w) i g b y s| from rfl,
      actual_native_odd_reference_signed_coefficient_eq_base A hInv α hN w i g b y s
        (hSub ⟨y,hy,rfl⟩) (hT hy)]
  let f : EB→B := U.piecewise c.symm (fun _=>q₀.val)
  have hf : Measurable f := (c.continuousOn_symm.mono hT).measurable_piecewise continuousOn_const hU
  have hF : ∀ y,f y∈(A.cover.opens i : Set B) := by
    intro y
    by_cases hy : y∈U
    · change U.piecewise c.symm (fun _=>q₀.val) y ∈ _
      rw [piecewise_eq_of_mem _ _ _ hy]
      exact hSub ⟨y,hy,rfl⟩
    · change U.piecewise c.symm (fun _=>q₀.val) y ∈ _
      rw [piecewise_eq_of_notMem _ _ _ hy]
      exact q₀.property
  let x : EB→A.cover.opens i := fun y=>⟨f y,hF y⟩
  have hx : Measurable x := hf.subtype_mk
  have heq (y : EB) (hy : y∈U) : (x y).val=c.symm y := by
    change U.piecewise c.symm (fun _=>q₀.val) y=c.symm y
    exact piecewise_eq_of_mem _ _ _ hy
  obtain ⟨_,hChart⟩ := actual_oriented_top_chart_map w η b U hU hT
  let g₀ := U.piecewise c.symm (fun _=>b)
  have hf' : f=ᵐ[N] g₀ := by
    filter_upwards [(withDensity_absolutelyContinuous (volume.restrict U) a).ae_le (ae_restrict_mem hU)] with y hy
    change U.piecewise c.symm (fun _=>q₀.val) y=U.piecewise c.symm (fun _=>b) y
    rw [piecewise_eq_of_mem _ _ _ hy,piecewise_eq_of_mem _ _ _ hy]
  have hBase : Measure.map (Subtype.val∘x) ν=η.measure.restrict W := by
    change Measure.map f ν=_
    rw [hρ,Measure.map_congr hf']
    exact hChart
  have hW : MeasurableSet W := by
    let k := c.source.piecewise c (fun _ : B=>(0:EB))
    have hk : Measurable k := c.continuousOn.measurable_piecewise continuousOn_const c.open_source.measurableSet
    have hE : W=c.source∩k⁻¹' U := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        have hs := c.map_target (hT hy)
        refine ⟨hs,?_⟩
        change k (c.symm y)∈U
        rw [show k (c.symm y)=c (c.symm y) from piecewise_eq_of_mem _ _ _ hs,
          c.right_inv (hT hy)]
        exact hy
      · rintro ⟨hz,h⟩
        change k z∈U at h
        rw [show k z=c z from piecewise_eq_of_mem _ _ _ hz] at h
        exact ⟨c z,h,c.left_inv hz⟩
    rw [hE]
    exact c.open_source.measurableSet.inter (hk hU)
  letI := Ch30IndependentUpstairsDensity.actual_native_Liouville_locally_finite w η
  letI : IsFiniteMeasure η.measure := CompactSpace.isFiniteMeasure
  letI : IsFiniteMeasure ν := by
    constructor
    have hMass := congrArg (fun m : Measure B=>m univ) hBase
    rw [Measure.map_apply ((measurable_subtype_coe : Measurable (Subtype.val : A.cover.opens i→B)).comp hx)
      MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hMass
    rw [hMass]
    exact measure_lt_top _ _
  exact ⟨x,hx,heq,actual_native_principal_Haar_lift_exact_base_coordinate_transport A hInv i g s
    η.measure ν W hW x hx hBase⟩

#print axioms actual_native_odd_physical_coefficient_eq_base
#print axioms actual_native_odd_reference_signed_coefficient_eq_base
#print axioms actual_native_odd_reference_borel_coordinates
end CannasHarness.Smooth.Ch30ActualPrincipalOdd

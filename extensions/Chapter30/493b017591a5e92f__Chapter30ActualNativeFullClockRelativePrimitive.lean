import CannasHarness.Chapter30ActualNativeClosedClockCylinder

/-! A single jointly smooth primitive of the actual full product-band
difference, not a family of primitives of its separate fixed layers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30ActualBasicBand Ch26InvariantExtension Ch30FiniteCoverVolume

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q]
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,E×ℝ)
local notation "IC" => ModelWithCorners.prod IR IJ
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => Q×Clock(r)

theorem actual_native_band_radial_clock_smooth {r : ℝ} :
    ContMDiff (ModelWithCorners.prod IR IR) IR ∞
      (fun x : ℝ×Clock(r) => bookNativeIsotopyClock x.2 x.1) := by
  apply (ContMDiff.subtypeVal_comp_iff (Clock(r)) _).mp
  change ContMDiff (ModelWithCorners.prod IR IR) IR ∞
    (fun x : ℝ×Clock(r) => x.2.val*Real.smoothTransition x.1)
  exact (contMDiff_subtype_val.comp contMDiff_snd).mul
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)

/-- The real homotopy time is independent from the signed physical clock.
This map takes the entire real-time domain to the same actual open band. -/
def actualNativeFullClockRadial {r : ℝ} (x : ℝ×Band(r)) : Band(r) :=
  (x.2.1,bookNativeIsotopyClock x.2.2 x.1)

theorem actual_native_full_clock_radial_smooth {r : ℝ} :
    ContMDiff IC IJ ∞ (actualNativeFullClockRadial (Q:=Q) (r:=r)) := by
  have hS : ContMDiff IJ IR ∞ (Prod.snd : Band(r)→Clock(r)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hs : ContMDiff IC IQ ∞ (fun x : ℝ×Band(r)=>x.2.1) :=
    (actual_native_stock_clock_first_smooth (P:=Q) r).comp contMDiff_snd
  have ht : ContMDiff IC IR ∞ (fun x : ℝ×Band(r)=>bookNativeIsotopyClock x.2.2 x.1) :=
    actual_native_band_radial_clock_smooth.comp (contMDiff_fst.prodMk (hS.comp contMDiff_snd))
  rw [modelWithCornersSelf_prod (E:=E) (F:=ℝ)]
  exact hs.prodMk ht

omit [ChartedSpace E Q] [TopologicalSpace Q] in
theorem actual_native_full_clock_radial_one {r : ℝ} (x : Band(r)) :
    actualNativeFullClockRadial (1,x)=x :=
  Prod.ext rfl (book_native_isotopy_clock_one x.2)

omit [ChartedSpace E Q] [TopologicalSpace Q] in
theorem actual_native_full_clock_radial_zero {r : ℝ} (hr : 0<r) (x : Band(r)) :
    actualNativeFullClockRadial (0,x)=actualNativeClockSection (bookNativeBandZero r hr) x.1 :=
  Prod.ext rfl (book_native_isotopy_clock_zero hr x.2)

omit [ChartedSpace E Q] [TopologicalSpace Q] in
theorem actual_native_full_clock_radial_at_zero {r : ℝ} (hr : 0<r) (q : Q) (s : ℝ) :
    actualNativeFullClockRadial (s,actualNativeClockSection (bookNativeBandZero r hr) q)=
      actualNativeClockSection (bookNativeBandZero r hr) q := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (0:ℝ)*Real.smoothTransition s=0
  exact zero_mul _

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
/-- At the preserved zero slice, the actual differential of the
homotopy annihilates the homotopy-time direction, not just its image
after restriction to tangents of the zero slice. -/
theorem actual_native_full_clock_radial_zero_time_jet {r : ℝ} (hr : 0<r) (q : Q) (s : ℝ) :
    (show (ℝ×(E×ℝ))→L[ℝ](E×ℝ) from mfderiv IC IJ
      (actualNativeFullClockRadial (Q:=Q)) (s,actualNativeClockSection (bookNativeBandZero r hr) q))
      (1,0)=0 := by
  let x : Band(r) := actualNativeClockSection (bookNativeBandZero r hr) q
  let j : ℝ→ℝ×Band(r) := fun a=>(a,x)
  have hJ : ContMDiff IR IC ∞ j := contMDiff_id.prodMk contMDiff_const
  have hDj : (show ℝ→L[ℝ](ℝ×(E×ℝ)) from mfderiv IR IC j s) 1=(1,0) := by
    rw [show j=(fun a=>(id a,x)) from rfl,
      mfderiv_prodMk (mdifferentiableAt_id (I:=IR)) (mdifferentiableAt_const (c:=x)),
      mfderiv_id,mfderiv_const]
    rfl
  have he : actualNativeFullClockRadial (Q:=Q) ∘ j = (fun _=>x) :=
    funext fun a=>actual_native_full_clock_radial_at_zero hr q a
  have h := mfderiv_comp s (actual_native_full_clock_radial_smooth.mdifferentiableAt (by simp) :
    MDifferentiableAt IC IJ actualNativeFullClockRadial (j s)) (hJ.mdifferentiableAt (by simp))
  rw [he,mfderiv_const] at h
  have h1 := DFunLike.congr_fun h (1:ℝ)
  change (0:(E×ℝ))=(show (ℝ×(E×ℝ))→L[ℝ](E×ℝ) from
    mfderiv IC IJ (actualNativeFullClockRadial (Q:=Q)) (j s))
    ((show ℝ→L[ℝ](ℝ×(E×ℝ)) from mfderiv IR IC j s) 1) at h1
  rw [hDj] at h1
  exact h1.symm

/-- One true Bochner-integral one-form on the whole original quotient
product; its smoothness includes the mixed clock derivatives. -/
def actualNativeFullClockPrimitive {r : ℝ}
    (Γ : Form (E×ℝ) (Band(r)) 2) : Form (E×ℝ) (Band(r)) 1 :=
  manifoldCylinderPrimitive (E:=E×ℝ) (k:=1) actualNativeFullClockRadial Γ 0 1

theorem actual_native_full_clock_primitive_smooth {r : ℝ}
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth) :
    (actualNativeFullClockPrimitive Γ).IsSmooth :=
  manifoldCylinderPrimitive_smooth (k:=1) _ actual_native_full_clock_radial_smooth Γ hΓ 0 1

theorem actual_native_full_clock_primitive_exterior {r : ℝ} (hr : 0<r)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth) (hΓC : Γ.IsClosed) :
    Form.exteriorDerivative (actualNativeFullClockPrimitive Γ)=Γ-
      Form.pullback (E:=E×ℝ) (Prod.fst : Band(r)→Q)
        (Form.pullback (E:=E) (actualNativeClockSection (bookNativeBandZero r hr)) Γ) := by
  have h := manifoldCylinderPrimitive_endpoint (k:=1) actualNativeFullClockRadial
    actual_native_full_clock_radial_smooth Γ hΓ hΓC 0 1
  rw [funext actual_native_full_clock_radial_one,funext (actual_native_full_clock_radial_zero hr)] at h
  change _=Form.pullback (E:=E×ℝ) (id:Band(r)→Band(r)) Γ-
    Form.pullback (E:=E×ℝ) (actualNativeClockSection (bookNativeBandZero r hr) ∘ Prod.fst) Γ at h
  rw [actual_native_fixed_clock_pullback_id] at h
  rw [←actual_native_cover_form_pullback_comp (Prod.fst : Band(r)→Q)
    (actualNativeClockSection (bookNativeBandZero r hr)) (actual_native_stock_clock_first_smooth r)
    (actual_native_clock_section_smooth _)]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
/-- Full ambient covector vanishing, not merely zero pullback to the
fixed hypersurface. -/
theorem actual_native_full_clock_primitive_at_zero {r : ℝ} (hr : 0<r)
    (Γ : Form (E×ℝ) (Band(r)) 2) (q : Q) :
    actualNativeFullClockPrimitive Γ (actualNativeClockSection (bookNativeBandZero r hr) q)=0 := by
  let x : Band(r) := actualNativeClockSection (bookNativeBandZero r hr) q
  have h (s : ℝ) : manifoldCylinderVertical (E:=E×ℝ) (k:=1) actualNativeFullClockRadial Γ s x=0 := by
    apply ContinuousAlternatingMap.ext
    intro u
    simp only [manifoldCylinderVertical,cylinderVertical,ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply (Γ (actualNativeFullClockRadial (s,x))).map_coord_zero (0:Fin 2)
    exact actual_native_full_clock_radial_zero_time_jet hr q s
  change (∫ s in (0:ℝ)..1,manifoldCylinderVertical (E:=E×ℝ) (k:=1) actualNativeFullClockRadial Γ s x)=0
  simp only [h,intervalIntegral.integral_zero]

#print axioms actual_native_full_clock_radial_smooth
#print axioms actual_native_full_clock_radial_zero_time_jet
#print axioms actual_native_full_clock_primitive_smooth
#print axioms actual_native_full_clock_primitive_exterior
#print axioms actual_native_full_clock_primitive_at_zero
end CannasHarness.Smooth.Ch30ActualFullSignedBand

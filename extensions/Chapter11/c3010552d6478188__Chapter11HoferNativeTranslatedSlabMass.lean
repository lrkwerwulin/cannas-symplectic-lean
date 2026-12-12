import CannasHarness.Chapter11HoferNativeAngularMaximumContraction

/-! True Cartesian slab integrals for an actual angularly periodic
field. Compact Fubini and one-period translation give a local
L¹ convolution mass bound in the original coordinate measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
noncomputable section
open scoped ContDiff Topology ENNReal
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeCoordinateSlab (a b : ℝ) : Set P := Icc a b ×ˢ Icc (0:ℝ) 1

def nativeCoordinateSlabIntegral (g : P→ℝ) (a b : ℝ) : ℝ :=
  ∫ z in nativeCoordinateSlab a b,g z ∂(volume : Measure P)

theorem native_coordinate_slab_compact (a b : ℝ) : IsCompact (nativeCoordinateSlab a b) :=
  isCompact_Icc.prod isCompact_Icc

theorem native_coordinate_slab_measurable (a b : ℝ) : MeasurableSet (nativeCoordinateSlab a b) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem native_coordinate_slab_mem_halfPlane (a b : ℝ) (ha : 0<a) :
    nativeCoordinateSlab a b⊆hoferOpenHalfPlane := fun _ hz=>⟨ha.trans_le hz.1.1,mem_univ _⟩

theorem native_coordinate_slab_integral_iterated (g : P→ℝ) (a b : ℝ) (hab : a≤b)
    (hg : ContinuousOn g (nativeCoordinateSlab a b)) :
    nativeCoordinateSlabIntegral g a b= ∫ x in a..b,∫ y in (0:ℝ)..1,g (x,y) := by
  have hint : IntegrableOn g (nativeCoordinateSlab a b) (volume : Measure P) :=
    hg.integrableOn_compact (native_coordinate_slab_compact _ _)
  unfold nativeCoordinateSlabIntegral nativeCoordinateSlab at *
  change (∫ z in Icc a b ×ˢ Icc (0:ℝ) 1,g z ∂volume.prod volume)=_
  rw [setIntegral_prod g hint,intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  exact integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le zero_le_one).symm

private theorem native_interval_integral_period_one_shift
    (f : ℝ→ℝ) (hf : Continuous f) (hP : Function.Periodic f 1) (b : ℝ) :
    (∫ t in (0:ℝ)..1,f (t+b))=∫ t in (0:ℝ)..1,f t := by
  have h := native_periodic_integral_centered_unit_eq f hf hP (b+1/2)
  rw [intervalIntegral.integral_comp_add_left] at h
  have hL : b+1/2+(-1/2:ℝ)=b := by ring
  have hU : b+1/2+(1/2:ℝ)=1+b := by ring
  rw [hL,hU] at h
  simpa only [intervalIntegral.integral_comp_add_right,zero_add] using h

/-- A bounded longitudinal shift cannot increase positive unit
slab mass beyond the three-row enlarged slab. Angular shift is
arbitrary, and uses actual periodicity rather than support. -/
theorem native_coordinate_slab_shift_integral_le
    (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane)
    (hP : ∀ s>0,Function.Periodic (fun t : ℝ=>g (s,t)) 1)
    (hNon : ∀ z∈hoferOpenHalfPlane,0≤g z)
    (s : ℝ) (hs : 1<s) (d : P) (hd : |d.1|≤1) :
    nativeCoordinateSlabIntegral (fun z : P=>g (z+d)) s (s+1)≤
      nativeCoordinateSlabIntegral g (s-1) (s+2) := by
  have hs0 : 0<s-1 := by linarith
  have hs12 : s-1≤s+2 := by linarith
  have srow (z : P) (hz : z∈nativeCoordinateSlab s (s+1)) : z+d∈hoferOpenHalfPlane := by
    refine ⟨?_,mem_univ _⟩
    change 0<z.1+d.1
    linarith [hz.1.1,(abs_le.mp hd).1]
  have hSC : ContinuousOn (fun z : P=>g (z+d)) (nativeCoordinateSlab s (s+1)) :=
    hg.comp (continuous_id.add continuous_const).continuousOn srow
  have hBC := hg.mono (native_coordinate_slab_mem_halfPlane (s-1) (s+2) hs0)
  rw [native_coordinate_slab_integral_iterated _ _ _ (by linarith) hSC,
    native_coordinate_slab_integral_iterated _ _ _ hs12 hBC]
  let m := fun x : ℝ=>∫ y in (0:ℝ)..1,g (x,y)
  have hE : (∫ x in s..(s+1),∫ y in (0:ℝ)..1,g ((x,y)+d)) = ∫ x in s..(s+1),m (x+d.1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : s≤s+1)] at hx
    have hX : 0<x+d.1 := by linarith [hx.1,(abs_le.mp hd).1]
    have hGc : Continuous (fun y : ℝ=>g (x+d.1,y)) := hg.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hX,mem_univ _⟩)
    exact native_interval_integral_period_one_shift _ hGc (hP _ hX) d.2
  rw [hE,intervalIntegral.integral_comp_add_right]
  have hWide : IntegrableOn g (Icc (s-1) (s+2) ×ˢ Icc (0:ℝ) 1) (volume : Measure P) :=
    hBC.integrableOn_compact (native_coordinate_slab_compact _ _)
  have hIR : Integrable g (((volume : Measure ℝ).restrict (Icc (s-1) (s+2))).prod
      ((volume : Measure ℝ).restrict (Icc (0:ℝ) 1))) := by
    rwa [Measure.prod_restrict]
  have hMI : IntervalIntegrable m volume (s-1) (s+2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs12]
    have hJ := hIR.integral_prod_left
    have hEq : (fun x : ℝ=>∫ y in Icc (0:ℝ) 1,g (x,y))=m := by
      funext x
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    rw [hEq] at hJ
    exact (show IntegrableOn m (Icc (s-1) (s+2)) volume from hJ).mono_set Ioc_subset_Icc_self
  apply intervalIntegral.integral_mono_interval _ _ _ _ hMI
  · linarith [(abs_le.mp hd).1]
  · linarith
  · linarith [(abs_le.mp hd).2]
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun x hx=>intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun y=>hNon (x,y) ⟨hs0.trans hx.1,mem_univ y⟩))

/-- Fubini estimate for bounded longitudinal translations supplied
by an arbitrary compact parameter space. Both true product
integrals are finite by compact continuity. -/
theorem native_coordinate_slab_kernel_positive_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (K : Set X) (hK : IsCompact K)
    (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane)
    (hP : ∀ s>0,Function.Periodic (fun t : ℝ=>g (s,t)) 1)
    (hNon : ∀ z∈hoferOpenHalfPlane,0≤g z)
    (s : ℝ) (hs : 1<s) (δ : X→P) (hδ : ContinuousOn δ K)
    (hD : ∀ y∈K,|(δ y).1|≤1) :
    IntegrableOn (fun z : P=>∫ y in K,g (z+δ y) ∂μ) (nativeCoordinateSlab s (s+1)) (volume : Measure P) ∧
    (∫ z in nativeCoordinateSlab s (s+1),∫ y in K,g (z+δ y) ∂μ ∂(volume : Measure P)) ≤
      μ.real K * nativeCoordinateSlabIntegral g (s-1) (s+2) := by
  let S := nativeCoordinateSlab s (s+1)
  let a := fun p : P×X=>g (p.1+δ p.2)
  let b := fun p : X×P=>g (p.2+δ p.1)
  have hsC := native_coordinate_slab_compact s (s+1)
  have hShift (z : P) (hz : z∈S) (y : X) (hy : y∈K) : z+δ y∈hoferOpenHalfPlane := by
    refine ⟨?_,mem_univ _⟩
    change 0<z.1+(δ y).1
    linarith [hz.1.1,(abs_le.mp (hD y hy)).1]
  have hC : ContinuousOn a (S×ˢ K) := hg.comp
    (continuous_fst.continuousOn.add (hδ.comp continuous_snd.continuousOn (fun p hp=>hp.2)))
    (fun p hp=>hShift p.1 hp.1 p.2 hp.2)
  have hC' : ContinuousOn b (K×ˢ S) := hg.comp
    (continuous_snd.continuousOn.add (hδ.comp continuous_fst.continuousOn (fun p hp=>hp.1)))
    (fun p hp=>hShift p.2 hp.2 p.1 hp.1)
  have hi := hC.integrableOn_compact (μ:=(volume : Measure P).prod μ) (hsC.prod hK)
  have hi' := hC'.integrableOn_compact (μ:=μ.prod (volume : Measure P)) (hK.prod hsC)
  have hFwd : Integrable a (((volume : Measure P).restrict S).prod (μ.restrict K)) := by
    rwa [Measure.prod_restrict]
  have hI : Integrable b ((μ.restrict K).prod ((volume : Measure P).restrict S)) := by
    rwa [Measure.prod_restrict]
  have hM (y : X) (hy : y∈K) :
      (∫ z in S,g (z+δ y) ∂(volume : Measure P))≤nativeCoordinateSlabIntegral g (s-1) (s+2) :=
    native_coordinate_slab_shift_integral_le g hg hP hNon s hs (δ y) (hD y hy)
  refine ⟨hFwd.integral_prod_left,?_⟩
  calc
    _=(∫ z in S×ˢ K,a z ∂(volume : Measure P).prod μ):=(setIntegral_prod a hi).symm
    _=(∫ z in K×ˢ S,b z ∂μ.prod (volume : Measure P)):=(setIntegral_prod_swap S K a).symm
    _=(∫ y in K,∫ z in S,g (z+δ y) ∂(volume : Measure P) ∂μ):=setIntegral_prod b hi'
    _≤(∫ _ in K,nativeCoordinateSlabIntegral g (s-1) (s+2) ∂μ):=
      setIntegral_mono_on hI.integral_prod_left (continuousOn_const.integrableOn_compact hK)
        hK.measurableSet hM
    _=_:=by rw [setIntegral_const,smul_eq_mul]

#print axioms native_coordinate_slab_integral_iterated
#print axioms native_coordinate_slab_shift_integral_le
#print axioms native_coordinate_slab_kernel_positive_bound
end CannasHarness.Smooth.Ch11HoferEnergy

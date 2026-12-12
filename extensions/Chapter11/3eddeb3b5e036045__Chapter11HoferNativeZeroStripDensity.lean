import CannasHarness.Chapter11HoferNativeLogPolarPositiveFlux

/-! True positive continuous densities cannot integrate to zero on
every bounded angular strip. The conclusion is used on the actual
slit and extended by continuity on the original plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4100000
noncomputable section
open scoped ContDiff ENNReal Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_zero_actual_strip_integrals_cont_nonnegative_density
    (D : P→ℝ) (hC : Continuous D) (hN : ∀ z,0≤D z)
    (hStrip : ∀ l r : ℝ,l≤r→
      (∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),D z ∂(volume.prod volume))=0)
    (z : P) (hz : z∈nativeHoferLogSlitStrip) : D z=0 := by
  by_contra hNe
  have hZ : 0<D z := lt_of_le_of_ne (hN z) (Ne.symm hNe)
  let l := z.1-1
  let r := z.1+1
  have hlz : l<z.1 := by dsimp [l]; linarith
  have hzr : z.1<r := by dsimp [r]; linarith
  have ht : z.2∈Ioo (0:ℝ) 1 := hz.2
  let S := Ioc l r×ˢ Ioc (0:ℝ) 1
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hI : IntegrableOn D S μ :=
    (hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let V := {w : P|0<D w}∩(Ioo l r×ˢ Ioo (0:ℝ) 1)
  have hO : IsOpen V := (isOpen_lt continuous_const hC).inter (isOpen_Ioo.prod isOpen_Ioo)
  have hNV : V.Nonempty := ⟨z,hZ,⟨hlz,hzr⟩,ht⟩
  have hM : 0<μ V := hO.measure_pos μ hNV
  have hSub : V⊆Function.support D∩S := fun w hw=>
    ⟨mem_support.mpr (ne_of_gt hw.1),⟨⟨hw.2.1.1,hw.2.1.2.le⟩,⟨hw.2.2.1,hw.2.2.2.le⟩⟩⟩
  have hIPos : 0<∫ w in S,D w ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hN) hI).mpr
      (hM.trans_le (measure_mono hSub))
  exact (ne_of_gt hIPos) (hStrip l r (hlz.trans hzr).le)

#print axioms native_zero_actual_strip_integrals_cont_nonnegative_density
end CannasHarness.Smooth.Ch11HoferEnergy

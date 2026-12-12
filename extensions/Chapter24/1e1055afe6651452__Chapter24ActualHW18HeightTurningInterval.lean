import CannasHarness.Chapter24ActualHW18HeightEnergyCurves

/-! The energy diagram genuinely has two turning heights above the bottom:
compactness away from the two poles, uniqueness of the bottom, and precise
endpoint and interior height-energy inequalities. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Topology
open Set Filter Function
namespace CannasHarness.Smooth.Ch24HW18

def sphericalHeightSublevel (j h : ℝ) : Set ℝ :=
  {z ∈ Ioo (-1) 1 | sphericalEffectiveHeightPotential j z ≤ h}

theorem sphericalHeightPotential_continuousOn (j : ℝ) :
    ContinuousOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) := by
  intro z hz
  exact (sphericalEffectiveHeightPotential_derivative j ⟨z,hz⟩).continuousAt.continuousWithinAt

theorem sphericalHeightSublevel_compact (j : ℝ) (hj : j ≠ 0) (h : ℝ) :
    IsCompact (sphericalHeightSublevel j h) := by
  let a := j^2/(2*(|h|+1))
  let r := Real.sqrt (max 0 (1-a))
  let C := Icc (-r) r
  have hh : 0 < |h| + 1 := by linarith [abs_nonneg h]
  have ha : 0 < a := div_pos (sq_pos_of_ne_zero hj) (mul_pos (by norm_num) hh)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrS : r^2 = max 0 (1-a) := Real.sq_sqrt (le_max_left _ _)
  have hr1 : r < 1 := by
    apply (Real.sqrt_lt' (show 0 < (1 : ℝ) by norm_num)).2
    rw [one_pow,max_lt_iff]
    exact ⟨by norm_num,by linarith⟩
  have hC : C ⊆ Ioo (-1) 1 := by
    intro z hz
    exact ⟨(neg_lt_neg hr1).trans_le hz.1,hz.2.trans_lt hr1⟩
  have hbound : sphericalHeightSublevel j h ⊆ C := by
    intro z hz
    have hz0 : 0 < 1-z^2 := axialRadicand_positive ⟨z,hz.1⟩
    have hzlo : -1 < z := hz.1.1
    have hzℓ := hz.2
    change j^2/(2*(1-z^2))+z ≤ h at hzℓ
    have hzj : j^2/(2*(1-z^2)) ≤ |h|+1 := by linarith [le_abs_self h]
    have hab : a ≤ 1-z^2 := by
      have ht := (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) hz0)).mp hzj
      apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) hh)).2
      change j^2 ≤ (1-z^2)*(2*(|h|+1))
      convert ht using 1
      ring
    have hsq : z^2 ≤ r^2 := by
      rw [hrS]
      exact (show z^2 ≤ 1-a by linarith).trans (le_max_right _ _)
    have hs : |z|^2 ≤ r^2 := by simpa only [sq_abs] using hsq
    exact abs_le.mp ((sq_le_sq₀ (abs_nonneg z) hr0).mp hs)
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun z : C => sphericalEffectiveHeightPotential j z.val
  have hf : Continuous f := (sphericalHeightPotential_continuousOn j).mono hC |>.restrict
  have hc : IsClosed (f ⁻¹' Iic h) := isClosed_Iic.preimage hf
  have hS : sphericalHeightSublevel j h = Subtype.val '' (f ⁻¹' Iic h) := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z,hbound hz⟩,hz.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hC x.property,hx⟩
  rw [hS]
  exact hc.isCompact.image continuous_subtype_val

theorem sphericalHeightSublevel_convex (j : ℝ) (hj : j ≠ 0) (h : ℝ) :
    Convex ℝ (sphericalHeightSublevel j h) :=
  (sphericalEffectiveHeightPotential_strictConvex j hj).convexOn.convex_le h

theorem sphericalEffectiveHeightPotential_uniqueMinimum (j : ℝ) (hj : j ≠ 0) :
    ∃! z : ℝ, z ∈ Ioo (-1) 1 ∧ IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) z := by
  let V := sphericalEffectiveHeightPotential j
  let S := sphericalHeightSublevel j (V 0)
  have hS : S.Nonempty := ⟨0,⟨by norm_num,le_rfl⟩⟩
  have hC : ContinuousOn V S := (sphericalHeightPotential_continuousOn j).mono fun _ hz => hz.1
  obtain ⟨c,hc,hmin⟩ := (sphericalHeightSublevel_compact j hj (V 0)).exists_isMinOn hS hC
  have hV : IsMinOn V (Ioo (-1) 1) c := by
    intro z hz
    by_cases he : V z ≤ V 0
    · exact hmin (show z ∈ S from ⟨hz,he⟩)
    · exact hc.2.trans (le_of_lt (lt_of_not_ge he))
  exact ⟨c,⟨hc.1,hV⟩,fun _ hz =>
    (sphericalEffectiveHeightPotential_strictConvex j hj).eq_of_isMinOn hz.2 hV hz.1 hc.1⟩

theorem sphericalHeightSublevel_closed_interval (j : ℝ) (hj : j ≠ 0) (h : ℝ)
    (hne : (sphericalHeightSublevel j h).Nonempty) :
    ∃ a b : ℝ, a ∈ sphericalHeightSublevel j h ∧ b ∈ sphericalHeightSublevel j h ∧
      sphericalHeightSublevel j h = Icc a b := by
  let C := sphericalHeightSublevel j h
  have hc := sphericalHeightSublevel_compact j hj h
  obtain ⟨a,ha,ham⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hbm⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨a,b,ha,hb,Subset.antisymm (fun z hz => ⟨ham hz,hbm hz⟩) ?_⟩
  exact (sphericalHeightSublevel_convex j hj h).ordConnected.out ha hb

theorem sphericalHeightSublevel_mem_interior (j h z : ℝ)
    (hz : z ∈ Ioo (-1) 1) (hV : sphericalEffectiveHeightPotential j z < h) :
    z ∈ interior (sphericalHeightSublevel j h) := by
  have hc := (sphericalEffectiveHeightPotential_derivative j ⟨z,hz⟩).continuousAt
  have hm : (sphericalEffectiveHeightPotential j) ⁻¹' Iio h ∈ 𝓝 z := hc (Iio_mem_nhds hV)
  apply mem_interior_iff_mem_nhds.2
  filter_upwards [isOpen_Ioo.mem_nhds hz,hm] with x hX hVx
  exact ⟨hX,(show sphericalEffectiveHeightPotential j x < h from hVx).le⟩

theorem sphericalHeightEnergy_turning_interval (j : ℝ) (hj : j ≠ 0) (h z₀ : ℝ)
    (hz₀ : z₀ ∈ Ioo (-1) 1) (h₀ : sphericalEffectiveHeightPotential j z₀ < h) :
    ∃ a b : ℝ, a < z₀ ∧ z₀ < b ∧ a ∈ Ioo (-1) 1 ∧ b ∈ Ioo (-1) 1 ∧
      sphericalHeightSublevel j h = Icc a b ∧
      sphericalEffectiveHeightPotential j a = h ∧ sphericalEffectiveHeightPotential j b = h ∧
      ∀ z ∈ Ioo a b, sphericalEffectiveHeightPotential j z < h := by
  obtain ⟨a,b,ha,hb,hEq⟩ := sphericalHeightSublevel_closed_interval j hj h ⟨z₀,hz₀,h₀.le⟩
  have hi := sphericalHeightSublevel_mem_interior j h z₀ hz₀ h₀
  rw [hEq,interior_Icc] at hi
  have ha' : sphericalEffectiveHeightPotential j a = h := by
    apply le_antisymm ha.2 (le_of_not_gt ?_)
    intro hh
    have hm := sphericalHeightSublevel_mem_interior j h a ha.1 hh
    rw [hEq,interior_Icc] at hm
    exact lt_irrefl _ hm.1
  have hb' : sphericalEffectiveHeightPotential j b = h := by
    apply le_antisymm hb.2 (le_of_not_gt ?_)
    intro hh
    have hm := sphericalHeightSublevel_mem_interior j h b hb.1 hh
    rw [hEq,interior_Icc] at hm
    exact lt_irrefl _ hm.2
  refine ⟨a,b,hi.1,hi.2,ha.1,hb.1,hEq,ha',hb',?_⟩
  intro z hz
  have hab := hi.1.trans hi.2
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := (Convex.mem_Ioo hab).1 hz
  have ht := (sphericalEffectiveHeightPotential_strictConvex j hj).2
    ha.1 hb.1 hab.ne hx hy hxy
  change sphericalEffectiveHeightPotential j (x*a+y*b) <
    x*sphericalEffectiveHeightPotential j a + y*sphericalEffectiveHeightPotential j b at ht
  rw [ha',hb',←add_mul,hxy,one_mul] at ht
  exact ht

theorem actualHeightEnergy_no_lower_levels (j : ℝ) {c h : ℝ}
    (hC : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : h < sphericalEffectiveHeightPotential j c) (t : AxialHeightDomain) (k : ℝ) :
    sphericalReducedHeightEnergy j t.val k ≠ h := by
  have hnon : 0 ≤ (1-t.val^2)*k^2 :=
    mul_nonneg (axialRadicand_positive t).le (sq_nonneg k)
  have hV : sphericalEffectiveHeightPotential j c ≤ sphericalEffectiveHeightPotential j t.val := hC t.property
  rw [sphericalReducedHeightEnergy_split]
  linarith

theorem actualHeightEnergy_bottom_level (j : ℝ) (hj : j ≠ 0) {c : ℝ}
    (hc : c ∈ Ioo (-1) 1) (hC : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (t : AxialHeightDomain) (k : ℝ) :
    sphericalReducedHeightEnergy j t.val k = sphericalEffectiveHeightPotential j c ↔
      t.val = c ∧ k = 0 := by
  have hpos := axialRadicand_positive t
  have hnon : 0 ≤ (1-t.val^2)*k^2 := mul_nonneg hpos.le (sq_nonneg k)
  have hV : sphericalEffectiveHeightPotential j c ≤ sphericalEffectiveHeightPotential j t.val := hC t.property
  rw [sphericalReducedHeightEnergy_split]
  constructor
  · intro he
    have heq : sphericalEffectiveHeightPotential j t.val = sphericalEffectiveHeightPotential j c := by linarith
    have hCm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) t.val :=
      fun _ hz => heq.le.trans (hC hz)
    refine ⟨(sphericalEffectiveHeightPotential_strictConvex j hj).eq_of_isMinOn
      hCm hC t.property hc,?_⟩
    have hz : (1-t.val^2)*k^2=0 := by linarith
    by_contra hK
    exact (mul_ne_zero hpos.ne' (pow_ne_zero _ hK)) hz
  · rintro ⟨hz,rfl⟩
    rw [zero_pow (by decide),mul_zero,zero_div,add_zero,hz]

theorem actualSphericalHeightEnergy_upper_diagram (j : ℝ) (hj : j ≠ 0) (h z₀ : ℝ)
    (hz₀ : z₀ ∈ Ioo (-1) 1) (h₀ : sphericalEffectiveHeightPotential j z₀ < h) :
    ∃ a b : ℝ, a < z₀ ∧ z₀ < b ∧ a ∈ Ioo (-1) 1 ∧ b ∈ Ioo (-1) 1 ∧
      sphericalHeightEnergyBranch j h a = 0 ∧ sphericalHeightEnergyBranch j h b = 0 ∧
      (∀ z ∈ Ioo a b, 0 < sphericalHeightEnergyBranch j h z) ∧
      ∀ (t : AxialHeightDomain) (k : ℝ),
        sphericalReducedHeightEnergy j t.val k = h ↔ t.val ∈ Icc a b ∧
          (k = sphericalHeightEnergyBranch j h t.val ∨ k = -sphericalHeightEnergyBranch j h t.val) := by
  obtain ⟨a,b,ha,hb,ha0,hb0,hE,hA,hB,hInner⟩ :=
    sphericalHeightEnergy_turning_interval j hj h z₀ hz₀ h₀
  refine ⟨a,b,ha,hb,ha0,hb0,?_,?_,?_,?_⟩
  · simp [sphericalHeightEnergyBranch,hA]
  · simp [sphericalHeightEnergyBranch,hB]
  · intro z hz
    have hZ : z ∈ Ioo (-1) 1 := ⟨ha0.1.trans hz.1,hz.2.trans hb0.2⟩
    exact Real.sqrt_pos.2 <| div_pos
      (mul_pos (by norm_num) (sub_pos.mpr (hInner z hz)))
      (axialRadicand_positive ⟨z,hZ⟩)
  · intro t k
    rw [sphericalReducedHeightLevel_two_graphs]
    have he : sphericalEffectiveHeightPotential j t.val ≤ h ↔ t.val ∈ Icc a b := by
      rw [← hE]
      exact ⟨fun hy => ⟨t.property,hy⟩,fun hy => hy.2⟩
    rw [he]

theorem sphericalHeightEnergyBranch_continuousOn (j h : ℝ) :
    ContinuousOn (sphericalHeightEnergyBranch j h) (Ioo (-1) 1) := by
  have ha : ContinuousOn (fun z => 2*(h-sphericalEffectiveHeightPotential j z)) (Ioo (-1) 1) :=
    continuousOn_const.mul (continuousOn_const.sub (sphericalHeightPotential_continuousOn j))
  have hd : ContinuousOn (fun z : ℝ => 1-z^2) (Ioo (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  exact Real.continuous_sqrt.comp_continuousOn (ha.div hd
    (fun z hz => (axialRadicand_positive ⟨z,hz⟩).ne'))

#print axioms sphericalHeightSublevel_compact
#print axioms sphericalEffectiveHeightPotential_uniqueMinimum
#print axioms sphericalHeightSublevel_closed_interval
#print axioms sphericalHeightEnergy_turning_interval
#print axioms actualHeightEnergy_no_lower_levels
#print axioms actualHeightEnergy_bottom_level
#print axioms actualSphericalHeightEnergy_upper_diagram
#print axioms sphericalHeightEnergyBranch_continuousOn
end CannasHarness.Smooth.Ch24HW18

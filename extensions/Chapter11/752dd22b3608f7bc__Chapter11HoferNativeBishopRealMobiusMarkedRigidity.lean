import CannasHarness.Chapter11HoferNativeBishopUnitDiskMobius

/-! The actual real-parameter source automorphisms on a marked unit disk.
A third marker kills this specific family parameter (not a classification
of all admissible Bishop charts or a historical normalization rule). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "B" => nativeBishopUnitMobius
local notation "denom" => nativeCayleyDenom

theorem native_bishop_real_mobius_fixed_identity_iff {p : ℝ} (hp : |p|<1)
    {w : ℂ} (hw : ‖w‖≤1) :
    B p w=w ↔ p=0 ∨ w=1 ∨ w= -1 := by
  unfold nativeBishopUnitMobius
  rw [div_eq_iff (native_bishop_mobius_denom_nonzero_closed_disk hp hw)]
  have h : w-(p:ℂ)-w*denom p w=(p:ℂ)*((w-1)*(w+1)) := by
    unfold nativeCayleyDenom
    ring
  rw [← sub_eq_zero,h,mul_eq_zero,mul_eq_zero,Complex.ofReal_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem native_bishop_mobius_third_distinct_marker
    {x y z : ℂ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ w : ℂ, (w=x ∨ w=y ∨ w=z) ∧ w≠1 ∧ w≠ -1 := by
  by_cases hx : x=1 ∨ x= -1
  · by_cases hy : y=1 ∨ y= -1
    · refine ⟨z,Or.inr (Or.inr rfl),?_,?_⟩ <;>
        rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact (hxy (hx.trans hy.symm)).elim
      · exact fun h=>hxz (hx.trans h.symm)
      · exact fun h=>hyz (hy.trans h.symm)
      · exact (hxy (hx.trans hy.symm)).elim
      · exact (hxy (hx.trans hy.symm)).elim
      · exact fun h=>hyz (hy.trans h.symm)
      · exact fun h=>hxz (hx.trans h.symm)
      · exact (hxy (hx.trans hy.symm)).elim
    · push Not at hy
      exact ⟨y,Or.inr (Or.inl rfl),hy⟩
  · push Not at hx
    exact ⟨x,Or.inl rfl,hx⟩

theorem native_bishop_real_mobius_three_fixed_markers_force_identity {p : ℝ} (hp : |p|<1)
    {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (B p x=x ∧ B p y=y ∧ B p z=z) ↔ p=0 := by
  constructor
  · rintro ⟨hX,hY,hZ⟩
    obtain ⟨w,hw,hn,hm⟩ := native_bishop_mobius_third_distinct_marker hxy hxz hyz
    have hOn : ‖w‖≤1 := by rcases hw with rfl|rfl|rfl <;> simp only [hx,hy,hz,le_refl]
    have hId : B p w=w := by rcases hw with rfl|rfl|rfl <;> assumption
    exact ((native_bishop_real_mobius_fixed_identity_iff hp hOn).1 hId).resolve_right
      (fun h=>h.elim hn hm)
  · intro h
    exact ⟨(native_bishop_real_mobius_fixed_identity_iff hp hx.le).2 (Or.inl h),
      (native_bishop_real_mobius_fixed_identity_iff hp hy.le).2 (Or.inl h),
      (native_bishop_real_mobius_fixed_identity_iff hp hz.le).2 (Or.inl h)⟩

theorem native_bishop_real_mobius_literal_displacement {p : ℝ} (hp : |p|<1)
    {w : ℂ} (hw : ‖w‖≤1) :
    B p w-w=((p:ℂ)*((w-1)*(w+1)))/denom p w ∧
    ‖B p w-w‖*‖denom p w‖=|p| * (‖w-1‖*‖w+1‖) := by
  have hd := native_bishop_mobius_denom_nonzero_closed_disk hp hw
  have h : B p w-w=((p:ℂ)*((w-1)*(w+1)))/denom p w := by
    unfold nativeBishopUnitMobius
    apply mul_right_cancel₀ hd
    rw [sub_mul,div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hd]
    unfold nativeCayleyDenom
    ring
  refine ⟨h,?_⟩
  rw [h,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd),
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem native_bishop_real_mobius_shared_normalized_marker_iff {p q : ℝ}
    (hp : |p|<1) (hq : |q|<1) {w : ℂ} (hw : ‖w‖≤1) :
    B p w=B q w ↔ p=q ∨ w=1 ∨ w= -1 := by
  have hdp := native_bishop_mobius_denom_nonzero_closed_disk hp hw
  have hdq := native_bishop_mobius_denom_nonzero_closed_disk hq hw
  unfold nativeBishopUnitMobius
  rw [div_eq_div_iff hdp hdq]
  have h : (w-(p:ℂ))*denom q w-(w-(q:ℂ))*denom p w=
      ((p:ℂ)-(q:ℂ))*((w-1)*(w+1)) := by
    unfold nativeCayleyDenom
    ring
  rw [←sub_eq_zero,h,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  simp only [Complex.ofReal_inj]

#print axioms native_bishop_real_mobius_fixed_identity_iff
#print axioms native_bishop_real_mobius_three_fixed_markers_force_identity
#print axioms native_bishop_real_mobius_literal_displacement
#print axioms native_bishop_real_mobius_shared_normalized_marker_iff
end CannasHarness.Smooth.Ch11HoferNativeBubble

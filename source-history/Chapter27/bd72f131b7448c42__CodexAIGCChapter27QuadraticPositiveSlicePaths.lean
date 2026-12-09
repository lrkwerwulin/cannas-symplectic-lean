import CannasHarness.CodexAIGCChapter27QuadraticPositiveSlice

/-! Explicit paths to the positive-axis sphere of the supplied model. -/
set_option autoImplicit false
set_option warningAsError true
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem positiveRadial_one {t : ℝ} (ht : 0 < t) (p : E × F) :
    positiveRadial t 1 p = p := by
  have hn : t+‖p.2‖^2 ≠ 0 := (add_pos_of_pos_of_nonneg ht (sq_nonneg _)).ne'
  simp [positiveRadial,scalePositive,div_self hn]

theorem joinedIn_positiveRadial {rp rm t : ℝ} (ht : 0 < t)
    {p : E × F} (hp : p ∈ boxSlice rp rm t) :
    JoinedIn (boxSlice rp rm t) (positiveRadial t 0 p) p := by
  have hA : Continuous (fun s : I ↦ (t+((s:ℝ)*‖p.2‖)^2)/(t+‖p.2‖^2)) :=
    (continuous_const.add ((continuous_subtype_val.mul continuous_const).pow _)).div_const _
  have hscale : Continuous (fun s : I ↦ scalePositive t s ‖p.2‖) :=
    Real.continuous_sqrt.comp hA
  have hC : Continuous (fun s : I ↦ positiveRadial t s p) :=
    (hscale.smul continuous_const).prodMk (continuous_subtype_val.smul continuous_const)
  let γ : Path (positiveRadial t 0 p) p := ⟨⟨_,hC⟩,rfl,positiveRadial_one ht p⟩
  exact ⟨γ,fun s ↦ positiveRadial_mem ht s.2 hp⟩

theorem positiveSlice_pathConnected_of_sphere {rp rm t : ℝ} (ht : 0 < t)
    (hp : Real.sqrt t < rp) (hm : 0 < rm)
    (hs : IsPathConnected (Metric.sphere (0 : E) (Real.sqrt t))) :
    IsPathConnected (boxSlice (E := E) (F := F) rp rm t) := by
  let S := boxSlice (E := E) (F := F) rp rm t
  let A := Metric.sphere (0:E) (Real.sqrt t)
  let g : E → E × F := fun x ↦ (x,0)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hAS : g '' A ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    have hxn : ‖x‖ = Real.sqrt t := by
      change dist x 0 = Real.sqrt t at hx
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    refine ⟨hxn ▸ hp, ?_, ?_⟩
    · change ‖(0:F)‖ < rm
      simpa only [norm_zero] using hm
    ·
      change ‖x‖^2 - ‖(0:F)‖^2 = t
      simp [hxn, Real.sq_sqrt ht.le]
  have hEnds (x : E × F) (hx : x ∈ S) : positiveRadial t 0 x ∈ g '' A := by
    let y := positiveRadial t 0 x
    have hy : y ∈ S := positiveRadial_mem ht ⟨le_rfl,zero_le_one⟩ hx
    have hz : y.2 = 0 := zero_smul ℝ x.2
    have hSq : ‖y.1‖^2=t := by
      have he : ‖y.1‖^2 - ‖y.2‖^2 = t := hy.2.2
      simpa [hz] using he
    refine ⟨y.1,?_,Prod.ext rfl hz.symm⟩
    change dist y.1 0 = Real.sqrt t
    rw [dist_zero_right, ← hSq, Real.sqrt_sq (norm_nonneg _)]
  have hpath : IsPathConnected (g '' A) := hs.image hg
  refine isPathConnected_iff.mpr ⟨hpath.nonempty.mono hAS,?_⟩
  intro x hx y hy
  exact (joinedIn_positiveRadial ht hx).symm.trans
    (((hpath.joinedIn _ (hEnds x hx) _ (hEnds y hy)).mono hAS).trans
      (joinedIn_positiveRadial ht hy))

end CannasHarness.Smooth.Ch27QuadraticSlice

import CannasHarness.Chapter28ActualBookCovectorEdgeDuality
import Mathlib.Analysis.Convex.Combination

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookPhysicalRadialDirections

variable {n : ℕ}
local notation "V" => ((Fin n → ℝ) →L[ℝ] ℝ)

/-- A genuine positive step into the unchanged physical Q, not the
closure of a linearized or separately presented tangent cone. -/
def actualBookPhysicalRadialDirections (bookQ : Set V) (q : V) : Set V :=
  {d | ∃ t : ℝ, 0 < t ∧ q+t • d ∈ bookQ}

local notation "C" => actualBookPhysicalRadialDirections

theorem actualBookPhysicalRadial_short_step {bookQ : Set V}
    (hConv : Convex ℝ bookQ) {q d : V} (hq : q∈bookQ)
    {s t : ℝ} (hs : 0<s) (hsQ : q+s • d ∈ bookQ)
    (ht : 0≤t) (hts : t≤s) : q+t • d ∈ bookQ := by
  apply hConv.segment_subset hq hsQ
  rw [segment_eq_image']
  refine ⟨t/s,⟨div_nonneg ht hs.le,(div_le_one hs).mpr hts⟩,?_⟩
  change q+(t/s) • (q+s • d-q) = q+t • d
  rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hs.ne']

theorem actualBookPhysicalRadial_convex {bookQ : Set V}
    (hConv : Convex ℝ bookQ) {q : V} (hq : q∈bookQ) : Convex ℝ (C bookQ q) := by
  rintro x ⟨sx,hsx,hx⟩ y ⟨sy,hsy,hy⟩ a b ha hb hab
  let t := min sx sy
  have ht : 0<t := lt_min hsx hsy
  have hxT := actualBookPhysicalRadial_short_step hConv hq hsx hx ht.le (min_le_left sx sy)
  have hyT := actualBookPhysicalRadial_short_step hConv hq hsy hy ht.le (min_le_right sx sy)
  refine ⟨t,ht,?_⟩
  have hForm : a • (q+t • x)+b • (q+t • y) = q+t • (a • x+b • y) := calc
    _ = (a+b) • q+t • (a • x+b • y) := by module
    _ = _ := by rw [hab,one_smul]
  exact hForm ▸ hConv hxT hyT ha hb hab

theorem actualBookPhysicalRadial_zero {bookQ : Set V} {q : V} (hq : q∈bookQ) :
    0 ∈ C bookQ q :=
  ⟨1,one_pos,by simpa only [smul_zero,add_zero] using hq⟩

theorem actualBookPhysicalRadial_nonnegative_smul {bookQ : Set V}
    {q d : V} (hq : q∈bookQ) (hd : d∈C bookQ q) {a : ℝ} (ha : 0≤a) :
    a • d ∈ C bookQ q := by
  rcases ha.eq_or_lt with hZ | hp
  · rw [←hZ,zero_smul]
    exact actualBookPhysicalRadial_zero hq
  · obtain ⟨t,ht,hqD⟩ := hd
    refine ⟨t/a,div_pos ht hp,?_⟩
    simpa only [smul_smul,div_mul_cancel₀ _ hp.ne'] using hqD

theorem actualBookPhysicalRadial_add {bookQ : Set V}
    (hConv : Convex ℝ bookQ) {q x y : V} (hq : q∈bookQ)
    (hx : x∈C bookQ q) (hy : y∈C bookQ q) :
    x+y ∈ C bookQ q := by
  have hH : (1/2 : ℝ) • x+(1/2 : ℝ) • y ∈ C bookQ q :=
    (actualBookPhysicalRadial_convex hConv hq) hx hy (by norm_num) (by norm_num) (by norm_num)
  have h := actualBookPhysicalRadial_nonnegative_smul hq hH (show 0≤(2:ℝ) by norm_num)
  have he : (2:ℝ) • ((1/2 : ℝ) • x+(1/2 : ℝ) • y) = x+y := by module
  exact he ▸ h

#print axioms actualBookPhysicalRadial_short_step
#print axioms actualBookPhysicalRadial_convex
#print axioms actualBookPhysicalRadial_add
end CannasHarness.Chapter28ActualBookPhysicalRadialDirections

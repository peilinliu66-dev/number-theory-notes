module

public import OPL.Liu757.Table

@[expose] public section

/-!
# Transporting block certificates to an arbitrary ground set
A Frame stores an actual embedding, not an inducedness assumption.
-/
namespace Liu757

open OpenProblemsLab.HY

structure Frame (α : Type*) where
  t : Fin 3
  g : Fin 9 → α
  inj : Function.Injective g

variable {α : Type*} [DecidableEq α] {O E B : Family α}
  {I J T : Finset α} {x y : α}

namespace Frame
open Block

def int (b : Frame α) : Finset α := inside b.g
def ext (b : Frame α) : Finset α := ends.image b.g
def uni (b : Frame α) : Finset α := (universal b.t).image b.g
def rows (b : Frame α) : Family α := edges b.g b.t
def mid (b : Frame α) : Family α := (inner b.t).image (Finset.image b.g)

def On (b : Frame α) (O E : Family α) : Prop := b.rows ⊆ E ∩ O

variable {b : Frame α}

theorem On.sub (h : b.On O E) : b.rows ⊆ E := Finset.Subset.trans h Finset.inter_subset_left
theorem On.fits (h : b.On O E) : Fits O E b.int := ⟨b.t,b.g,b.inj,h,rfl⟩
theorem On.inside (h : b.On O E) : b.int ⊆ verts E := h.fits.sub
theorem On.ends (h : b.On O E) : b.ext ⊆ verts E := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e,he,hie⟩ := all_ends b.t i hi
  exact subset_verts (h.sub (Finset.mem_image_of_mem (Finset.image b.g) he))
    (Finset.mem_image_of_mem b.g hie)

theorem seven (b : Frame α) : b.int.card = 7 :=
  (Finset.card_image_of_injective _ b.inj).trans Block.seven
theorem two (b : Frame α) : b.ext.card = 2 :=
  (Finset.card_image_of_injective _ b.inj).trans ends_size
theorem six (b : Frame α) : b.rows.card = 6 :=
  (Finset.card_image_of_injective _ (Finset.image_injective b.inj)).trans (Block.six b.t)
theorem sixteen (b : Frame α) : (pos b.rows b.int).card = 16 := image_sixteen b.inj b.t

theorem disj (b : Frame α) : Disjoint b.ext b.int := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hy
  exact Finset.disjoint_left.mp end_disjoint hi (b.inj he ▸ hj)

theorem touch (b : Frame α) {e : Finset α} (he : e ∈ b.rows) : ¬ Disjoint e b.int := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi,hI⟩ := Finset.not_disjoint_iff.mp (contact b.t f hf)
  exact Finset.not_disjoint_iff.mpr ⟨b.g i,Finset.mem_image_of_mem b.g hi,
    Finset.mem_image_of_mem b.g hI⟩

theorem mid_sub (b : Frame α) : b.mid ⊆ b.rows :=
  Finset.image_subset_image (Finset.filter_subset ..)

theorem mid_avoid (b : Frame α) :
    ∃ e ∈ b.rows, e ∉ b.mid := by
  obtain ⟨he,hn⟩ := end_rows b.t
  refine ⟨_,Finset.mem_image_of_mem (Finset.image b.g) he,?_⟩
  intro ha
  obtain ⟨f,hf,hh⟩ := Finset.mem_image.mp ha
  exact hn (Finset.image_injective b.inj hh ▸ hf)

theorem push (b : Frame α) {U : Finset (Fin 9)}
    (hu : ∀ e ∈ base b.t, (e ∩ U).Nonempty) : IsTransversal b.rows (U.image b.g) := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨i,hi⟩ := hu _ he
  obtain ⟨hie,hiu⟩ := Finset.mem_inter.mp hi
  exact ⟨b.g i,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem b.g hie,
    Finset.mem_image_of_mem b.g hiu⟩⟩

theorem one (b : Frame α) (hx : x ∈ b.int) :
    ∃ T ⊆ b.int, T.card = 3 ∧ x ∈ T ∧ IsTransversal b.rows T := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨S,_,hi',hs,hc,ht⟩ := prescribe b.t i hi
  exact ⟨S.image b.g,Finset.image_subset_image hs,
    (Finset.card_image_of_injective _ b.inj).trans hc,Finset.mem_image_of_mem b.g hi',b.push ht⟩

theorem three (b : Frame α) : ∃ T ⊆ b.int, T.card = 3 ∧ IsTransversal b.rows T := by
  have h : b.int.Nonempty := Finset.card_pos.mp (by rw [b.seven]; decide)
  obtain ⟨x,hx⟩ := h
  obtain ⟨T,hs,hc,_,ht⟩ := b.one hx
  exact ⟨T,hs,hc,ht⟩

theorem twin (b : Frame α) (R : Finset (Fin 9)) (hr : R ∈ twins b.t) :
    R.image b.g ⊆ b.int ∧ (R.image b.g).card = 2 ∧
    IsTransversal b.rows (R.image b.g ∪ b.ext) := by
  obtain ⟨hc,_,hs,ht⟩ := twins_valid _ _ hr
  refine ⟨Finset.image_subset_image hs,(Finset.card_image_of_injective _ b.inj).trans hc,?_⟩
  simpa [Finset.image_union,ext] using b.push ht

theorem two_with_ends (b : Frame α) :
    ∃ T ⊆ b.int, T.card = 2 ∧ IsTransversal b.rows (T ∪ b.ext) := by
  obtain ⟨R,hr⟩ := (twins_exist b.t).1
  exact ⟨_,b.twin R hr⟩

theorem universal_with_ends (b : Frame α) (hx : x ∈ b.uni) :
    ∃ T ⊆ b.int, T.card = 2 ∧ x ∈ T ∧ IsTransversal b.rows (T ∪ b.ext) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨R,hr,hx⟩ := (twins_exist b.t).2 i hi
  obtain ⟨hs,hc,ht⟩ := b.twin R hr
  exact ⟨_,hs,hc,Finset.mem_image_of_mem b.g hx,ht⟩

def read (b : Frame α) (T : Finset α) : Finset (Fin 9) :=
  interior.filter fun i => b.g i ∈ T

theorem read_eq (b : Frame α) (T : Finset α) : (b.read T).image b.g = T ∩ b.int := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_inter.mpr ⟨hg,Finset.mem_image_of_mem b.g hi⟩
  · intro hx
    obtain ⟨hxt,hxi⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hxi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hxt⟩,rfl⟩

theorem read_card (b : Frame α) (T : Finset α) : (b.read T).card = (T ∩ b.int).card := by
  rw [← b.read_eq, Finset.card_image_of_injective _ b.inj]

theorem few (b : Frame α) (h : IsTransversal b.mid T) (hc : (T ∩ b.int).card ≤ 2) :
    b.read T ∈ twins b.t := by
  apply twins_exhaust b.t _ (Finset.mem_powerset.mpr (Finset.filter_subset ..))
    ((b.read_card _).le.trans hc)
  intro e he
  obtain ⟨x,hx⟩ := h _ (Finset.mem_image_of_mem (Finset.image b.g) he)
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hxe
  exact ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp he).2 hi,hxt⟩⟩⟩

theorem mid_lower (b : Frame α) (h : IsTransversal b.mid T) : 2 ≤ (T ∩ b.int).card := by
  by_contra! hn
  have hk := (twins_valid _ _ (b.few h hn.le)).1
  rw [b.read_card] at hk
  omega

theorem forces (b : Frame α) (h : IsTransversal b.rows T) (hc : (T ∩ b.int).card ≤ 2) :
    b.ext ⊆ T := by
  have hk := b.few (h.mono b.mid_sub) hc
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e,he,hie,hd,he'⟩ := twins_miss _ _ hk i hi
  obtain ⟨y,hy⟩ := h _ (Finset.mem_image_of_mem (Finset.image b.g) he)
  obtain ⟨hye,hyt⟩ := Finset.mem_inter.mp hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hye
  rcases Finset.mem_union.mp (all_labels _ _ he hj) with hji|hje
  · exact False.elim (Finset.disjoint_left.mp hd hj (Finset.mem_filter.mpr ⟨hji,hyt⟩))
  have heq := Finset.mem_singleton.mp (show j ∈ ({i} : Finset (Fin 9)) by
    rw [← he']; exact Finset.mem_inter.mpr ⟨hj,hje⟩)
  rwa [←heq]

def Easy (b : Frame α) (x y : α) : Prop :=
  ∃ T ⊆ b.int, T.card = 3 ∧ IsTransversal b.rows T ∧ x ∈ T ∧ y ∈ T

theorem pair (b : Frame α) (hx : x ∈ b.int) (hy : y ∈ b.int) :
    b.Easy x y ∨
    ((x ∈ b.uni ∨ y ∈ b.uni) ∧ (∃ e ∈ b.rows, x ∈ e ∧ y ∈ e) ∧
      (∀ R, IsTransversal b.mid R → (R ∩ b.int).card ≤ 2 → ¬ (x ∈ R ∧ y ∈ R)) ∧
      ∃ u ∈ b.ext, ∃ T ⊆ b.int, T.card = 3 ∧ IsTransversal b.rows (insert u T) ∧
        x ∈ T ∧ y ∈ T) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  rcases pair_table b.t _ hi _ hj with ⟨S,hs,hsi,hsj⟩|⟨hu,⟨e,he,hei,hej⟩,havoid,u,hu',S,hs,hsi,hsj⟩
  · obtain ⟨hc,hsub,ht⟩ := plain_valid _ _ hs
    exact .inl ⟨_,Finset.image_subset_image hsub,
      (Finset.card_image_of_injective _ b.inj).trans hc,b.push ht,
      Finset.mem_image_of_mem _ hsi,Finset.mem_image_of_mem _ hsj⟩
  right
  refine ⟨hu.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _),
    ⟨_,Finset.mem_image_of_mem _ he,Finset.mem_image_of_mem _ hei,Finset.mem_image_of_mem _ hej⟩,
    ?_,?_⟩
  · rintro R hR hc ⟨hi',hj'⟩
    exact havoid _ (b.few hR hc) ⟨Finset.mem_filter.mpr ⟨hi,hi'⟩,
      Finset.mem_filter.mpr ⟨hj,hj'⟩⟩
  · obtain ⟨hc,hsub,ht⟩ := side_valid _ _ hu' _ hs
    exact ⟨_,Finset.mem_image_of_mem _ hu',_,Finset.image_subset_image hsub,
      (Finset.card_image_of_injective _ b.inj).trans hc,
      by simpa [Finset.image_insert] using b.push ht,
      Finset.mem_image_of_mem _ hsi,Finset.mem_image_of_mem _ hsj⟩

theorem prescribed_pair (b : Frame α) (hx : x ∈ b.int) (hy : y ∈ b.int) :
    ∃ u ∈ b.ext, ∃ T ⊆ b.int, T.card = 3 ∧ IsTransversal b.rows (insert u T) ∧
      x ∈ T ∧ y ∈ T := by
  rcases b.pair hx hy with ⟨T,hs,hc,ht,hxt,hyt⟩|h
  · have hne : b.ext.Nonempty := Finset.card_pos.mp (by rw [b.two]; decide)
    obtain ⟨u,hu⟩ := hne
    refine ⟨u,hu,T,hs,hc,?_,hxt,hyt⟩
    intro e he
    obtain ⟨p,hp⟩ := ht e he
    obtain ⟨hpe,hpt⟩ := Finset.mem_inter.mp hp
    exact ⟨p,Finset.mem_inter.mpr ⟨hpe,Finset.mem_insert_of_mem hpt⟩⟩
  exact h.2.2.2

end Frame

theorem Fits.frame (h : Fits O E I) : ∃ b : Frame α, b.On O E ∧ I = b.int := by
  obtain ⟨t,g,hg,he,hi⟩ := h
  exact ⟨⟨t,g,hg⟩,he,hi⟩

end Liu757

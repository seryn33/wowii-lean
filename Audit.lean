import WowiiLean.WOWII177
import WowiiLean.WOWII182_183
import WowiiLean.WOWII392e
import WowiiLean.WOWII392eFamily

/-!
# Type checks and axiom audit

Each `audit` theorem states that the proved theorem has definitionally the type of the statement in
formal-conjectures at commit e7cc25ef (or its negation, for 392e).
-/

theorem audit177.{u} : type_of% @WrittenOnTheWallII.GraphConjecture177.conjecture177.{u} := @proof177.{u}
theorem audit182.{u} : type_of% @WrittenOnTheWallII.GraphConjecture182.conjecture182.{u} := @proof182.{u}
theorem audit183.{u} : type_of% @WrittenOnTheWallII.GraphConjecture183.conjecture183.{u} := @proof183.{u}
theorem audit392e : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture392e.conjecture392e.{0}) := disproof.{0}

#print axioms proof177
#print axioms proof182
#print axioms proof183
#print axioms disproof
#print axioms Family392e.family
#print axioms audit177
#print axioms audit182
#print axioms audit183
#print axioms audit392e

-- The same check for every universe.
theorem audit392e_all.{u} :
    ¬ (type_of% @WrittenOnTheWallII.GraphConjecture392e.conjecture392e.{u}) := disproof.{u}

#print axioms audit392e_all

import Arxiv_2603_16004_reverse_proof
import Arxiv_2603_16004_second_proof

/-!
# Wave 2 type checks and axiom audit (arXiv:2603.16004)

Each `audit` theorem states that the delivered theorem has definitionally the type of the
statement in formal-conjectures at commit e7cc25ef.
-/

theorem auditReverse : type_of% @Arxiv.«2603.16004».reverse_strategy_wins := @FC2Permutation.proof_reverse_strategy_wins
theorem auditSecond : type_of% @Arxiv.«2603.16004».second_player_wins := @FC2PermutationSecond.proof_second_player_wins

#print axioms FC2Permutation.proof_reverse_strategy_wins
#print axioms FC2PermutationSecond.proof_second_player_wins
#print axioms auditReverse
#print axioms auditSecond

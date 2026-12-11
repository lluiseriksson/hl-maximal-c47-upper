CC = gcc
CFLAGS = -O2 -fopenmp -frounding-math -fno-fast-math

.PHONY: all verify verify-c99 verify-neg verify-lean clean

all: verify/verify_c99_c47

verify/verify_c99_c47: verify/verify_c99_c47.c
	$(CC) $(CFLAGS) verify/verify_c99_c47.c -ldl -lm -o verify/verify_c99_c47

verify-c99: verify/verify_c99_c47
	OMP_NUM_THREADS=4 ./verify/verify_c99_c47 cert/cert_c47_world_record.json 36

verify-neg: verify/verify_c99_c47
	python3 verify/run_neg_controls.py cert/cert_c47_world_record.json ./verify/verify_c99_c47

verify-lean:
	cd lean && LEAN_PATH=. lean -o C47Formal.olean C47Formal.lean && LEAN_PATH=. lean -o C47CertCheck.olean C47CertCheck.lean && LEAN_PATH=. lean AuditAxioms.lean

verify: verify-c99 verify-neg verify-lean

clean:
	rm -f verify/verify_c99_c47 lean/*.olean
